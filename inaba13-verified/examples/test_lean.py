#!/usr/bin/env python3
"""Regenerate small Lean instances in a temporary directory and check them.
Run 'lake build Inaba13.IntSpec' first. No large integral tables are needed.
"""
import json
from pathlib import Path
import subprocess
import tempfile

from find_cover import from_json, lean_text, propose, read_points


CASES = [
    ("empty", []),
    ("one", [[0, 0]]),
    ("repeated", [[1, 1]]*13),
    ("collinear", [[2*i, 0] for i in range(13)]),
    ("translated", [[10**160 + 2*i, f"{i-30}/23"] for i in range(13)]),
    ("separated", [[-i*10**100, '0.' + '0'*100 + str(i)] for i in range(13)]),
]


def main():
    root = Path(__file__).resolve().parents[1]
    contents = ['import Inaba13.IntSpec']
    for i, (label, raw) in enumerate(CASES):
        pts = read_points(json.dumps(raw))
        proof = from_json(pts, json.dumps(propose(pts, seed=100+i, budget=5000)))
        print(f'{label}: {len(pts)} points, {proof["disks"]} disks', flush=True)
        source = lean_text(proof).removeprefix('import Inaba13.IntSpec')
        contents.append(source.replace('Instance', f'BatchCase{i}'))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'BatchCase.lean'
        path.write_text('\n'.join(contents), encoding='utf-8')
        subprocess.run(['lake', 'env', 'lean', '-s65536', str(path)], cwd=root, check=True)
    print('Lean instance regression checks passed.')


if __name__ == '__main__':
    main()
