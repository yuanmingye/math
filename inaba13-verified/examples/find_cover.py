#!/usr/bin/env python3
"""Propose a grid witness and emit a self-contained Lean check of a rational instance.

Usage: python3 examples/find_cover.py points.json --lean Instance.lean
The numerical search is not trusted. Both the final Python test and
Inaba13.Witness.check use only integers. The proof of the universal
theorem does not run or import this program.
"""
from __future__ import annotations

import argparse
from decimal import Decimal
from fractions import Fraction
import json
import math
from pathlib import Path
from random import Random
import sys

N = 10**8
SCALE = Fraction(20000001, 20000000)
RHO = 0.9999999
ROOT3 = math.sqrt(3)
XY = tuple[int, int]
Point = tuple[Fraction, Fraction]


def rational(x) -> Fraction:
    if isinstance(x, bool) or not isinstance(x, (str, int, Decimal)):
        raise ValueError("each coordinate must be an integer, a finite decimal or a rational string")
    return Fraction(x)


def read_points(text: str) -> list[Point]:
    data = json.loads(text, parse_float=Decimal)
    if not isinstance(data, list) or len(data) > 13:
        raise ValueError("expected a JSON list of zero to thirteen [x, y] pairs")
    out = []
    for p in data:
        if not isinstance(p, list) or len(p) != 2:
            raise ValueError("a point needs exactly two coordinates")
        out.append((rational(p[0]), rational(p[1])))
    return out


def clear_denominators(pts: list[Point]) -> tuple[int, list[XY]]:
    d = math.lcm(*(v.denominator for pt in pts for v in pt))
    return d, [(int(x*d), int(y*d)) for x, y in pts]


def valid_pairs(pairs) -> bool:
    return isinstance(pairs, list) and all(
        isinstance(pair, (list, tuple)) and len(pair) == 2
        and all(type(coord) is int for coord in pair) for pair in pairs
    )


def check(d: int, pts: list[XY], centres: list[XY]) -> bool:
    """The predicate in Inaba13/Witness.lean. All comparisons are exact."""
    if type(d) is not int or d <= 0 or not valid_pairs(pts) or not valid_pairs(centres):
        return False
    if len(pts) != len(centres):
        return False
    for (x, y), (u, v) in zip(pts, centres):
        if (N*x - d*u)**2 + (N*y - d*v)**2 >= ((N-4)*d)**2:
            return False
        for a, b in centres:
            if (u, v) != (a, b) and (u-a)**2 + (v-b)**2 < (2*N+8)**2:
                return False
    return True


def components(pts: list[Point]) -> list[list[int]]:
    """Connected components at distance strictly less than 4 after shrinking."""
    unseen = set(range(len(pts)))
    groups = []
    while unseen:
        first = min(unseen)
        block = [first]
        unseen.remove(first)
        for i in block:
            x, y = pts[i]
            for j in sorted(unseen):
                u, v = pts[j]
                if (x-u)**2 + (y-v)**2 < (4*SCALE)**2:
                    block.append(j)
                    unseen.remove(j)
        groups.append(block)
    return groups


def lat(z: complex) -> complex:
    """For each of three adjacent rows take its nearest even-spaced vertex."""
    m = round(z.imag / ROOT3)
    def at(j: int) -> complex:
        return complex(2*round((z.real - j)/2) + j, ROOT3*j)
    return min((at(m-1), at(m), at(m+1)), key=lambda q: abs(z-q))


def trial(local: list[complex], shift: complex, rot: complex) -> tuple[list[complex], bool] | None:
    placed = [rot*z + shift for z in local]
    near = [lat(z) for z in placed]
    errors = [z-k for z, k in zip(placed, near)]
    i = max(range(len(placed)), key=lambda j: abs(errors[j]))
    g = abs(errors[i])
    corrected = False
    if g > RHO:
        if g >= 1.027:
            return None
        # In a floating-point search we also try the thin rim. The exact
        # certificate below is the sole acceptance criterion for outputs.
        delta = (RHO/g - 1)*errors[i]
        placed = [z+delta for z in placed]
        shift += delta
        near = [lat(z) for z in placed]
        if any(abs(z-k) > RHO+1e-12 for z, k in zip(placed, near)):
            return None
        corrected = True
    return [rot.conjugate()*(k-shift) for k in near], corrected


def propose(pts: list[Point], seed: int, budget: int) -> dict:
    d, p = clear_denominators(pts)
    blocks = components(pts)
    # Keep absolute locations as fractions, including enormous translations.
    # The only coordinates converted to floating point are offsets bounded
    # by the component diameter, at most 48 after scaling.
    def offset(i: int, origin: Point) -> complex:
        x, y = pts[i]
        return complex(float((x-origin[0])/SCALE), float((y-origin[1])/SCALE))
    local = [[offset(i, pts[b[0]]) for i in b] for b in blocks]
    rng = Random(seed)
    for tries in range(1, budget+1):
        angle = math.tau*rng.random()
        rot = complex(math.cos(angle), math.sin(angle))
        out = [(0, 0)]*len(pts)
        repairs = 0
        for block, coords in zip(blocks, local):
            u, v = rng.random(), rng.random()
            res = trial(coords, complex(2*u+v, ROOT3*v), rot)
            if res is None:
                break
            centres, corrected = res
            repairs += int(corrected)
            x, y = pts[block[0]]
            for i, c in zip(block, centres):
                out[i] = (round(N*(x+SCALE*Fraction(c.real))),
                          round(N*(y+SCALE*Fraction(c.imag))))
        else:
            if check(d, p, out):
                return dict(denominator=d, point_numerators=p,
                            centre_denominator=N, assigned_numerators=out,
                            disks=len(set(out)), blocks=len(blocks),
                            corrected_blocks=repairs, trials=tries, seed=seed)
    raise RuntimeError("trial limit reached without a certificate; this gives no counterexample")


def from_json(pts: list[Point], text: str) -> dict:
    """Check an existing integer certificate against the actual input."""
    data = json.loads(text)
    d, p = clear_denominators(pts)
    if not isinstance(data, dict):
        raise ValueError("expected an object")
    c = data.get('assigned_numerators')
    if type(data.get('centre_denominator')) is not int or data['centre_denominator'] != N:
        raise ValueError("incorrect grid scale")
    if not check(data.get('denominator'), data.get('point_numerators'), c):
        raise ValueError("invalid integer witness")
    if data['denominator'] != d or data['point_numerators'] != [list(pt) for pt in p]:
        raise ValueError("certificate does not match the input")
    c = [tuple(pt) for pt in c]
    if type(data.get('disks')) is not int or data['disks'] != len(set(c)):
        raise ValueError("incorrect centre count")
    # Ignore any metadata about the search run. Only return checked data.
    return dict(denominator=d, point_numerators=p, centre_denominator=N,
                assigned_numerators=c, disks=len(set(c)))


def lean_text(result: dict) -> str:
    def array(points: list[XY]) -> str:
        return '#v[' + ',\n   '.join(f'({x}, {y})' for x, y in points) + ']'
    p, c, d = result['point_numerators'], result['assigned_numerators'], result['denominator']
    n = len(p)
    if not check(d, p, c):
        raise ValueError("invalid integer witness")
    k = len({tuple(pt) for pt in c})
    return f"""import Inaba13.IntSpec

/-! A particular finite instance. This file does not use the universal
13-point theorem. Input numerators are divided by d; centre numerators
are divided by 100000000. -/
namespace Instance
open Inaba13.Witness

def d : ℤ := {d}
def p (i : Fin {n}) : Point :=
  ({array(p)} : Vector Point {n})[i]
def c (i : Fin {n}) : Point :=
  ({array(c)} : Vector Point {n})[i]

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem checked : check d p c = true := by decide +kernel

theorem disk_count : (Finset.univ.image c).card = {k} := by decide +kernel

theorem quantitative : Geometry (decode d ∘ p) c :=
  (check_iff.mp checked).2

theorem covered :
    ∃ C : Finset ℂ, C.card ≤ {k} ∧
      (C : Set ℂ).PairwiseDisjoint (fun z => Metric.closedBall z 1) ∧
      ∀ i, ∃ z ∈ C, dist (decode d (p i)) z < 1 := by
  obtain ⟨C,hc,hd,hp⟩ := counted checked
  exact ⟨C,hc.trans disk_count.le,hd,hp⟩

#print axioms checked
#print axioms disk_count
#print axioms covered
end Instance
"""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', type=Path)
    ap.add_argument('--lean', type=Path, help='write a new standalone Lean instance file')
    ap.add_argument('--certificate', type=Path, help='check a saved JSON witness instead of searching')
    ap.add_argument('--budget', type=int, default=20000)
    ap.add_argument('--seed', type=int, default=13)
    args = ap.parse_args()
    try:
        if args.budget <= 0:
            raise ValueError("the trial limit must be positive")
        pts = read_points(args.input.read_text(encoding='utf-8'))
        if args.certificate:
            result = from_json(pts, args.certificate.read_text(encoding='utf-8'))
        else:
            result = propose(pts, args.seed, args.budget)
        if args.lean:
            with args.lean.open('x', encoding='utf-8') as f:
                f.write(lean_text(result))
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0
    except (ValueError, ZeroDivisionError, OSError, RuntimeError, OverflowError) as ex:
        print(f"find_cover: {ex}", file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
