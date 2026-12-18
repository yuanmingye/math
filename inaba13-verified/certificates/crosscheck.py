#!/usr/bin/env python3
"""Independent accounting for all annuli, using Python integers only.

Read literal weights and ray words from the Lean source, with no C++ data.
Check the ray recurrence, radial schedule, symmetry reduction and cap of
every sum. This is a diagnostic. It assumes the cell charges as input.
Lean additionally checks each charge and the real-analysis justification.
"""
from collections import defaultdict
from pathlib import Path
import re


SRC = Path(__file__).resolve().parents[1] / 'Inaba13'
CHECKS = SRC / 'Checks'
UNIT = 10**7
PREC = 10**15
WORD = 2**24 - 1


def require(condition, why):
    if not condition:
        raise ValueError(why)


def schedule():
    s = (SRC/'Schedule.lean').read_text('utf-8')
    jobs = {}
    for label, pars, left, right in re.findall(
            r'def job(\d+) : Schedule := ⟨⟨([\d,]+)⟩,(\d+),(\d+)⟩', s):
        L, p, n, u, K, d, m = map(int, pars.split(','))
        a, b, step = int(left), int(right), 2*u+1
        end = p + step*n
        require(L > 0 and n > 0 and K > 0 and end <= 100000, label)
        require(100000*p <= a*L < b*L <= 100000*end, label)
        require((64*step*K)**2 + (17*end)**2 <= (d*K)**2, label)
        require(20*(d+148) <= 128*L, label)
        target = 193300 if 196875 <= a and b <= 203125 else (173700 if a >= 406250 else 134500)
        require(m <= target and label not in jobs, label)
        jobs[label] = (L, p+u, n, step, K, d+148, m, a, b)
    order = re.findall(r'job(\d+)', s.split('def jobs :')[1].split('def chainTest')[0])
    require(len(set(order)) == len(order) == len(jobs) == 48, 'job list')
    last = 6250
    for label in order:
        require(jobs[label][-2] == last, 'gap at job '+label)
        last = jobs[label][-1]
    require(last == 4800000, 'final endpoint')
    return jobs


def load_weights():
    table = defaultdict(dict)
    for path in sorted(CHECKS.glob('W??s???.lean')):
        text = path.read_text('utf-8')
        [(L, h)] = re.findall(r'theorem tab_valid : Certified (\d+) (\d+) tab', text)
        fees = table[int(L), int(h)]
        leaves = re.findall(
            r'def d(\d+) : Nat := 0x([0-9a-f]+)\s+def f\1 : Nat → Nat := leaf (\d+) (\d+) d\1\b',
            text)
        require(len(leaves) == text.count(' : Nat → Nat := leaf '), str(path))
        for _, raw, start, length in leaves:
            num, start, length = int(raw, 16), int(start), int(length)
            for j in range(start, start+length):
                word = num & WORD
                num >>= 24
                if word:
                    require(j not in fees, f'duplicate index {j}')
                    fees[j] = WORD - word
            require(num == 0, str(path))
    require(len(table) == 5, 'grid count')
    return table


def rays(K):
    text = (CHECKS/f'R{K}.lean').read_text('utf-8')
    rx, ry = [int(re.search(fr'def r{axis}{K} : Nat := 0x([0-9a-f]+)', text)[1], 16)
              for axis in 'xy']
    mask = 2**32 - 1
    out = []
    for i in range(2*K):
        t = 3141592653589793*(2*i+1)//(24*K)
        a = [PREC]
        for j in range(1, 19):
            a.append(a[-1]*t//(PREC*j))
        cos = sum(a[0::4]) - sum(a[2::4])
        sin = sum(a[1::4]) - sum(a[3::4])
        b = sin*577350269189625//PREC
        x = ((cos-b)//2)*2**32//PREC
        y = b*2**32//PREC
        require(x == rx & mask and y == ry & mask and x >= y >= 0, f'ray {K}:{i}')
        rx >>= 32
        ry >>= 32
        out.append((2*x+y, x+2*y, x-y))
    require(rx == ry == 0, 'extra direction words')
    return out


def mass(L, q, dirs, weights, seen):
    t = 2*q+1
    total = 0
    for a, b, c in dirs:
        z = t*c >> 33
        x = ((t*a >> 33) + z + 2)//3 % L
        y = ((t*b >> 33) + 1 - z)//3 % L
        if x < y:
            x, y = y, x
        # Fold the two halves of a cell into the closed canonical triangle.
        if 2*x+y <= L:
            i, j = x, y
        elif x+2*y >= 2*L:
            i, j = L-y, L-x
        elif x+y <= L:
            i, j = L-x-y, y
        else:
            i, j = L-x, x+y-L
        if i < j:
            i, j = j, i
        if j < 0 or 2*i+j > L:
            raise ValueError('outside the triangular sector')
        index = i*L+j
        seen.add(index)
        total += weights[index]
    return total


def main():
    jobs = schedule()
    tables = load_weights()
    visited = defaultdict(set)
    counts = defaultdict(lambda: [0, 0, 0])
    print('job    L    K  rings   target    max-ceil           worst q    minimum slack in sum')
    for label, (L, q0, n, step, K, h, target, _, _) in jobs.items():
        dirs = rays(K)
        w = tables[L, h]
        used = visited[L, h]
        maximum, worst = max((mass(L, q, dirs, w, used), q)
                             for q in range(q0, q0+step*n, step))
        ceiling = (maximum+2*K-1)//(2*K) - UNIT
        slack = 2*K*(UNIT+target)-maximum
        require(slack >= 0, f'job {label} at {worst}')
        print(f'{label:>3} {L:5} {K:4} {n:6} {target:8} {ceiling:11} {worst:17} {slack:23}',
              flush=True)
        r = counts[L, h]
        r[0] += 1
        r[1] += n
        r[2] += n*2*K
    print('L tolerance-numerator jobs annuli representatives angular-terms')
    rows = []
    for (L, h), prices in tables.items():
        require(prices.keys() == visited[L, h], f'unused or missing prices at {L}')
        jobs, n, terms = counts[L, h]
        row = (jobs, n, len(prices), terms)
        rows.append(row)
        print(L, h, *row)
    totals = tuple(map(sum, zip(*rows)))
    require(totals == (48, 13716, 291209, 26071712), 'totals')
    print('Total', *totals)
    print('Schedule, ray and sum cross-check OK. Integral certificates are checked by Lean.')


if __name__ == '__main__':
    main()
