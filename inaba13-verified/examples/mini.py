"""Assemble the dependency-free numerical example from the real inputs.
By default compare it byte for byte. Pass --print to print a new version.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def read(relative):
    return (ROOT/relative).read_text(encoding="utf-8")


def between(s, first, last):
    return s[s.index(first):s.index(last)].rstrip()


def build():
    parts = ["""/-!
Run with Lean 4.24.0 alone. No Mathlib, Lake, Python or network is needed.
Derived by examples/mini.py from 1920 trapezoids, the integer evaluator, 26 weight
certificates, 108 ray directions, 3 rejection tests and a 13-point witness.
It verifies numerical data only. For the deductions over the reals, see
QuickCheck.lean and examples/Instance.lean. The universal theorem is in
Inaba13.lean and the end-to-end verification is described in README.md.
-/"""]
    fine = read('Inaba13/FineBase.lean')
    pure = between(fine, 'def N :', 'lemma lo_sq') + '\n\n' + between(fine, 'def w (', 'def node')
    parts.append('namespace Inaba13.Fine\nset_option maxRecDepth 20000\n' +
                 'set_option maxHeartbeats 0\n' + pure.replace('ℕ', 'Nat') +
                 '\n#print axioms numeric\nend Inaba13.Fine')
    for part in ('Binary', 'Rows', 'RayBits', 'MassTree', 'Checks/R54'):
        s = read('Inaba13/' + part + '.lean')
        parts.append('\n'.join(t for t in s.splitlines() if not t.startswith('import ')).strip())
    quick = read('QuickCheck.lean')
    parts.append(between(quick, 'namespace Inaba13.Regression', 'theorem cell').replace(
        'open Fast Stride', 'open Fast'))
    parts.append(between(quick, '-- Charge one unit', 'def v : Block'))
    parts.append("""theorem ring_data : MassTree tab 1216 1 rx54 ry54 108 1094526000 76 1 :=
  .batch 76 1 (by decide +kernel)

#print axioms rays54
#print axioms cost
#print axioms tab_valid
#print axioms ring_data
end Inaba13.Regression""")
    parts.append(read('Inaba13/Witness.lean').strip())
    sample = between(read('examples/Instance.lean'), 'namespace Instance', 'theorem disk_count')
    parts.append(sample.replace('ℤ', 'Int') + '\n\n#print axioms checked\nend Instance')
    return '\n\n'.join(parts) + '\n'


if __name__ == '__main__':
    if sys.argv[1:] == ['--print']:
        print(build(), end='')
    elif sys.argv[1:]:
        raise SystemExit('usage: python3 examples/mini.py [--print]')
    elif read('Mini.lean') != build():
        raise SystemExit('Mini.lean does not match the main source files.')
    else:
        print('Mini.lean matches the bundled project.')
