#!/usr/bin/env python3
"""Convert witnesses into Lean source. Does not need Lean or any .olean files.

The plan is supplied with this program. A copy of its integer parameters
is checked independently in Inaba13/Schedule.lean and Ledger.lean.
"""

import argparse
import collections
from pathlib import Path

PLAN = Path(__file__).with_name("plan.txt")


def data(l, h, base):
    rows = collections.defaultdict(dict)
    for row in (base / f"data-{l}-{h}.dat").read_text().splitlines():
        i, j, s, w = row.split()
        assert 0 <= int(j) <= int(i) and int(i) * 2 + int(j) <= l
        assert int(j) not in rows[int(i)] and 0 < int(s) + 20 < 2**24
        rows[int(i)][int(j)] = (int(s), int(w, 16))
    return rows


def cut(g, a, b, vals):
    if b <= a:
        raise ValueError()
    if b == a + 1:
        return vals[a]
    m = (a + b) // 2
    return g(m, cut(g, a, m, vals), cut(g, m, b, vals))


def tree(g, vals):
    return cut(g, 0, len(vals), vals)


# Encode small groups of nearby representatives together. Splitting large
# rows into subtrees keeps kernel recursion and peak memory bounded.
header = """open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
"""


def makecert(vals, width=9):
    bins = []
    for j, val in vals.items():
        if not bins or bins[-1][0][0] + width <= j:
            bins.append([])
        bins[-1].append((j, val[1]))

    def leaf(bin):
        b = bin[0][0]
        if len(bin) == 1:
            return f"(fun _ => 0x{bin[0][1]:x})"
        m = 4 + max(
            w.bit_length() for j, w in bin
        )  # last four instruction bits may be zero
        pack = sum(w << (m * (j - b)) for j, w in bin)
        return f"(chunk {b} {m} 0x{pack:x})"

    return tree(
        lambda i, x, y: f"(join {bins[i][0][0] - 1} {x} {y})", [leaf(b) for b in bins]
    )


# Store complements in 24-bit fields. A zero field is an unused slot,
# charged at the largest allowed value by the Lean checker.
def mkdecl(l, h, beg, vals, id, p, pad=20):
    weight = sum((16777215 - x - pad) << (24 * i) for i, (x, w) in vals.items())
    n = max(vals) + 1
    p(f"def d{id} : Nat := 0x{weight:x}")
    p(f"def f{id} : Nat → Nat := leaf {beg} {n} d{id}")
    p(f"theorem p{id} : Certified {l} {h} f{id} :=")
    p(f"  .block {beg} {n} d{id} {makecert(vals)} (by decide +kernel)")


def combined(l, h, ch, name, p):
    names = [v[1] for v in ch]
    body = tree(lambda i, x, y: f"(join {ch[i][0] - 1} {x} {y})", names)
    pr = tree(
        lambda i, x, y: f"(Certified.fork {ch[i][0] - 1} {x} {y})", [v[2] for v in ch]
    )
    p(f"def {name} : Nat → Nat :=\n  {body}")
    p(f"theorem {name}_valid : Certified {l} {h} {name} :=\n  {pr}")


def emit(out, base, l, h, idx, maxlen=150, size=5350):
    rows = data(l, h, base)
    leaves = []
    for r, s in rows.items():
        a = None
        for j, v in s.items():
            if a is None or j - a >= maxlen:
                a = j
                leaves.append((r * l + j, {}))
            leaves[-1][1][j - a] = v
    blocks = []
    for beg, v in leaves:
        wt = len(v) + max(v) / 160 + 0.75
        if not blocks or blocks[-1][0] > size:
            blocks.append([0, []])
        blocks[-1][1].append((beg, v))
        blocks[-1][0] += wt
    names = []
    for z, (_, block) in enumerate(blocks):
        b = f"W{idx:02d}s{z:03d}"
        with open(out / f"{b}.lean", "w") as file:

            def p(t):
                print(t, file=file)

            p("import Inaba13.Rows")
            p(header)
            p("namespace Inaba13.Fast." + b)
            ch = []
            for id, (beg, vals) in enumerate(block):
                mkdecl(l, h, beg, vals, id, p)
                ch.append((beg, "f" + str(id), "p" + str(id)))
            combined(l, h, ch, "tab", p)
            p("end Inaba13.Fast." + b)
        names.append((block[0][0], b + ".tab", b + ".tab_valid"))
        print(f"{b} {l} {h} {len(block)} {sum(len(x[1]) for x in block)}", flush=True)
    with open(out / f"W{idx:02d}.lean", "w") as file:

        def p(t):
            print(t, file=file)

        for _, k, _ in names:
            p("import Inaba13.Checks." + k.split(".")[0])
        p(header)
        p("namespace Inaba13.Fast")
        combined(l, h, names, f"weights{idx}", p)
        p("end Inaba13.Fast")


# Each row of the plan specifies p, n, the odd radial step, K, and the cap.
def fromjobs(src=PLAN):
    stream = iter(Path(src).read_text().splitlines())
    block = 0
    for k, row in enumerate(stream):
        l, h, _pen, cnt = map(int, row.split())
        for i in range(cnt):
            p, n, s, K, t = map(int, next(stream).split())
            assert (
                s > 0
                and s % 2 == 1
                and n * K > 0
                and p + n * s <= 100000
                and (64 * s * K) ** 2 + (17 * (p + n * s)) ** 2 <= ((h - 148) * K) ** 2
            )
            yield block, k, l, h, p, n, s, K, t
            block += 1


def dirs(K):
    """Pack 2K midpoint directions into two natural numbers."""
    x = y = 0
    for k in reversed(range(2 * K)):
        C = 10**15
        t = 3141592653589793 * (2 * k + 1) // (24 * K)
        v = C
        co = v
        si = 0
        for i in range(1, 19):
            v = v * t // (C * i)
            if i % 4 == 0:
                co += v
            if i % 4 == 1:
                si += v
            if i % 4 == 2:
                co -= v
            if i % 4 == 3:
                si -= v
        b = si * 577350269189625 // C
        a = (co - b) // 2
        x = x * (1 << 32) + a * (1 << 32) // C
        y = y * (1 << 32) + b * (1 << 32) // C
    return x, y


def create_rays(out):
    kinds = sorted({j[-2] for j in fromjobs()})
    for K in kinds:
        x, y = dirs(K)
        f = out / f"R{K}.lean"
        f.write_text(f"""import Inaba13.RayBits
{header}
namespace Inaba13.Fast
def rx{K} : Nat := 0x{x:x}
def ry{K} : Nat := 0x{y:x}
theorem rays{K} : checkRays {K} rx{K} ry{K} = true := by decide +kernel
end Inaba13.Fast
""")
        print(f"R{K}", flush=True)


# Break each sum into short kernel reductions and combine their theorems
# using the two constructors of MassTree.
def build(out, j, chunk=12500, each=190000):
    i, k, l, _h, p, n, s, K, t = j
    q = p + s // 2

    def typ(q, n):
        return f"MassTree weights{k} {l} {s} rx{K} ry{K} {2 * K} {2 * K * (10000000 + t)} {q} {n}"

    a = max(1, chunk // (2 * K))
    d = max(1, each // (2 * K * a)) * a
    blocks = []
    mk = lambda m, x, y: f"(MassTree.append {x} {y})"
    for z, start in enumerate(range(0, n, d)):
        finish = min(n, start + d)
        base = f"M{i:02d}s{z:03d}"
        name = f"mass{i}_{z}"
        parts = []
        with (out / f"{base}.lean").open("w") as f:

            def w(s):
                print(s, file=f)

            w("import Inaba13.MassTree")
            w(f"import Inaba13.Checks.W{k:02d}")
            w(f"import Inaba13.Checks.R{K}")
            w(header)
            w("namespace Inaba13.Fast")
            for off in range(start, finish, a):
                r = min(a, finish - off)
                cur = q + s * off
                xyz = f"{name}_{off}"
                parts.append(xyz)
                w(
                    f"theorem {xyz} : {typ(cur, r)} := .batch {cur} {r} (by decide +kernel)"
                )
            w(
                f"theorem {name} : {typ(q + s * start, finish - start)} :=\n  {tree(mk, parts)}"
            )
            w("end Inaba13.Fast")
        print(f"{base} {i} {k} {2 * K * (finish - start)}", flush=True)
        blocks.append((base, name))
    with (out / f"M{i:02d}.lean").open("w") as f:
        for g, b in blocks:
            print(f"import Inaba13.Checks.{g}", file=f)
        print(header, file=f)
        print("namespace Inaba13.Fast", file=f)
        print(
            f"theorem sums{i} : {typ(q, n)} :=\n  {tree(mk, [b for g, b in blocks])}",
            file=f,
        )
        print("end Inaba13.Fast", file=f)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "data", type=Path, help="directory containing data-L-h.dat files"
    )
    parser.add_argument(
        "out", type=Path, help="new directory for the generated .lean modules"
    )
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    jobs = list(fromjobs())
    grids = dict.fromkeys((k, l, h) for _, k, l, h, *_ in jobs)
    for k, l, h in grids:
        emit(args.out, args.data, l, h, k)
    create_rays(args.out)
    for job in jobs:
        build(args.out, job)


if __name__ == "__main__":
    main()
