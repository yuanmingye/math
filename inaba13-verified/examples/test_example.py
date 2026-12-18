"""Regression and cross-checks. Only the bundled Lean proofs are authoritative."""
import copy
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
from random import Random
import unittest

from find_cover import (N, SCALE, check, components, from_json, lean_text, propose,
                        read_points)


HERE = Path(__file__).resolve().parent


class TestExample(unittest.TestCase):
    def assert_geometry(self, pts, result):
        centres = [(Q(x, N), Q(y, N)) for x, y in result['assigned_numerators']]
        self.assertEqual(len(pts), len(centres))
        self.assertEqual(len(set(centres)), result['disks'])
        for (x, y), (a, b) in zip(pts, centres):
            self.assertLess((x-a)**2 + (y-b)**2, (1 - Q(4, N))**2)
        for (x, y), (a, b) in combinations(set(centres), 2):
            self.assertGreaterEqual((x-a)**2 + (y-b)**2, (2 + Q(8, N))**2)
        restored = from_json(pts, json.dumps(result))
        self.assertEqual(lean_text(restored), lean_text(result))

    def test_bundled(self):
        pts = read_points((HERE/'points.json').read_text())
        result = from_json(pts, (HERE/'instance.json').read_text())
        self.assert_geometry(pts, result)
        self.assertEqual(result['disks'], 12)
        self.assertEqual(lean_text(result), (HERE/'Instance.lean').read_text())
        self.assert_geometry(pts, propose(pts, 1, 20000))

    def test_bad_certificate(self):
        pts = read_points((HERE/'points.json').read_text())
        result = json.loads((HERE/'instance.json').read_text())
        for field, val in [('denominator', -10), ('centre_denominator', N-1),
                           ('disks', 11), ('assigned_numerators', []),
                           ('assigned_numerators', 23), ('point_numerators', None)]:
            with self.subTest(field=field):
                with self.assertRaises(ValueError):
                    from_json(pts, json.dumps({**result, field: val}))
        for pair in ([True, 0], [0.5, 0], [20*N, 0], [0], 'x'):
            invalid = copy.deepcopy(result)
            invalid['assigned_numerators'][0] = pair
            with self.assertRaises(ValueError):
                from_json(pts, json.dumps(invalid))
        with self.assertRaises(ValueError):
            from_json(list(reversed(pts)), json.dumps(result))

    def test_signed_decimal_and_rejection(self):
        self.assertEqual(read_points('[[-0.1, "1/10"], [3e-7, 5]]'),
                         [(Q(-1, 10), Q(1, 10)), (Q(3, 10**7), Q(5))])
        for bad in ('[true]', '[[true, 0]]', '[[0, 1, 2]]', '{}', 'null',
                    '[[1, NaN]]', '[[0, "2/0"]]', json.dumps([[0, 0]] * 14)):
            with self.subTest(text=bad):
                with self.assertRaises((ZeroDivisionError, ValueError)):
                    read_points(bad)

    def test_borderline(self):
        self.assertTrue(check(1, [(0, 0)], [(0, N-5)]))
        self.assertFalse(check(1, [(0, 0)], [(0, N-4)]))
        p = [(0, 0), (2, 0)]
        self.assertTrue(check(1, p, [(-4, 0), (2*N+4, 0)]))
        self.assertFalse(check(1, p, [(-4, 0), (2*N+3, 0)]))
        self.assertEqual(components([(0, 0), (4*SCALE, 0)]), [[0], [1]])
        self.assertEqual(components([(0, 0), (4*SCALE-Q(1, 10**80), 0)]), [[0, 1]])

    def test_extremes(self):
        for pts in ([], [(Q(0), Q(0))]*13, [(Q(2*i), Q(0)) for i in range(13)],
                    [(Q(10**200 + 3*i), Q(-10**180 + i, 7)) for i in range(13)],
                    [(Q(-i*10**150), Q(1, 2**i)) for i in range(13)]):
            self.assert_geometry(pts, propose(pts, 123, 20000))

    def test_rational_samples(self):
        rng = Random(20261217)
        for index in range(280):
            n = index % 14
            bound = [5, 30, 200, 10**20][(index//14) % 4]
            def coord():
                return Q(rng.randint(-bound, bound), rng.randrange(1, 30))
            pts = [(coord(), coord()) for _ in range(n)]
            self.assert_geometry(pts, propose(pts, index, 20000))


if __name__ == '__main__':
    unittest.main(verbosity=2)
