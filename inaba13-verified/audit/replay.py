#!/usr/bin/env python3
"""Restartable kernel replay for Inaba13.

The default starts fresh. --resume trusts previously completed LOCAL
runs and checks their hashes, order and counts. Do not resume a directory
from an untrusted source. --inspect checks a transcript, not a proof.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LIB = Path('.lake/build/lib/lean')
os.chdir(ROOT)
os.environ.setdefault('LEAN_NUM_THREADS', '1')
SIZE = 451
LINE = re.compile(r'^\[(\d+)/451\] (\S+) \((\d+) declarations, (\d+) s\)$', re.M)
GOALS = re.findall(r'\x60(Inaba13[\w.]+)', Path('Replay.lean').read_text().split(
    'private def required')[1].split('private def project')[0])


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def inventory(content):
    rows = [s.split() for s in content.splitlines() if s]
    require(len(rows) == SIZE + 1 and rows[-1][0] == 'total', 'invalid inventory')
    names, entries, counts = [], [], []
    for j, (n, name, items, size) in enumerate(rows[:-1], 1):
        require(int(n) == j and name not in names and
                (name == 'Inaba13' or name.startswith('Inaba13.')), 'invalid module order')
        require(0 <= int(size) <= int(items), 'invalid declaration count')
        names.append(name)
        entries.append(int(items))
        counts.append(int(size))
    require([int(x) for x in rows[-1][1:]] == [SIZE, sum(entries), sum(counts)],
            'inventory totals disagree')
    require(names[-2:] == ['Inaba13.Ledger','Inaba13'], 'missing root modules')
    require(len(GOALS) == 43 and len(set(GOALS)) == 43, 'wrong list of required results')
    return names, entries, counts


def read_progress(s, order, first, last, segment=False):
    names, entries, counts = order
    require('uncaught exception' not in s and 'error: ' not in s and 'sorryAx' not in s,
            'diagnostic in transcript')
    lines = LINE.findall(s)
    require(len(lines) == last-first, f'expected {last-first} modules, saw {len(lines)}')
    for j, (i, m, c, _) in enumerate(lines, first):
        require(int(i) == j+1 and names[j] == m and int(c) == counts[j],
                f'unexpected line at module {j+1}: {i} {m} {c}')
    if segment:
        require(f'Replay segment ({first}, {last}] of {SIZE}. Exact preceding module list confirmed.' in s,
                'missing header')
        require(f'Previous {sum(entries[:first])} declaration entries compared with proof inputs.' in s,
                'missing prefix comparison')
        require(f'Segment OK ({first}, {last}]: {last-first} modules, '
                f'{sum(counts[first:last])} declarations.' in s, 'incomplete interval')
    if last == SIZE:
        require(re.findall(r'^checked (Inaba13[\w.]+)$', s, re.M) == GOALS,
                'the required conclusions were not all checked')


def full_report(s, order):
    read_progress(s, order, 0, SIZE)
    intervals = re.findall(r'^Segment OK \((\d+), (\d+)\]: (\d+) modules, (\d+) declarations\.$', s, re.M)
    end = None
    for a, b, n, c in intervals:
        i, j = int(a), int(b)
        require((end is None or i == end) and i < j <= SIZE and int(n) == j-i and
                int(c) == sum(order[2][i:j]), 'intervals do not match')
        header, footer = f'Replay segment ({i}, {j}] of {SIZE}.', f'Segment OK ({i}, {j}]:'
        require(s.count(header) == 1 and s.count(footer) == 1, 'ambiguous interval')
        piece = s[s.index(header):]
        piece = piece[:piece.index(footer) + len(piece[piece.index(footer):].splitlines()[0])]
        read_progress(piece, order, i, j, True)
        end = j
    if intervals:
        require(end == SIZE, 'last interval did not reach the root')
    else:
        require(f'Kernel replay OK: {SIZE} project modules, {sum(order[2])} declarations.' in s,
                'missing completion message')
    print(f'Records agree: {SIZE} modules, {sum(order[2])} distinct declarations, '
          f'{len(GOALS)} target declarations, no gaps or repeats.')


def snapshot(order):
    paths = [Path(x) for x in ('lean-toolchain','lakefile.toml','lake-manifest.json',
             'Replay.lean','audit/Order.lean','audit/Segment.lean','audit/replay.py')]
    for m in order[0]:
        paths.append(Path(m.replace('.','/')+'.lean'))
        paths.append(LIB / (m.replace('.','/')+'.olean'))
    return ''.join(f'{digest(p)}  {p}\n' for p in paths)


def run(args):
    subprocess.run(['lake','build','Inaba13'], check=True)
    plan = subprocess.check_output(['lake','env','lean','--run','audit/Order.lean'], text=True)
    order = inventory(plan)
    fingerprint = snapshot(order)
    start = args.after
    if args.resume:
        work = args.resume.resolve()
        require(work.joinpath('order').read_text() == plan, 'inventory changed; start a fresh run')
        require(work.joinpath('inputs').read_text() == fingerprint, 'inputs changed; start a fresh run')
        require(int(work.joinpath('start').read_text()) == start,
                'use the same starting boundary as in the original run')
    else:
        work = Path(tempfile.mkdtemp(prefix='replay-', dir=ROOT/'.lake'))
        work.joinpath('order').write_text(plan)
        work.joinpath('inputs').write_text(fingerprint)
        work.joinpath('start').write_text(str(start))
    print(f'Working directory: {work}', flush=True)
    i = start
    logs = []
    while i < args.until:
        done = work / f'{i:03d}.ok'
        log = work / f'{i:03d}.log'
        if done.exists():
            j, d = done.read_text().split()
            j = int(j)
            require(i < j <= args.until and digest(log) == d, 'invalid checkpoint')
            read_progress(log.read_text(), order, i, j, True)
            print(f'Resuming after locally verified interval ({i}, {j}].', flush=True)
        else:
            j = min(i + args.width, args.until)
            require(snapshot(order) == fingerprint, 'input files changed')
            cmd = ['lake','env','lean','-s65536','--run','audit/Segment.lean',str(i),str(j)]
            print(stamp(), *cmd, flush=True)
            with log.open('w') as out, subprocess.Popen(
                cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
            ) as proc:
                for line in proc.stdout:
                    out.write(line)
                    out.flush()
                    print(line, end='', flush=True)
                require(proc.wait() == 0, f'Lean failed at ({i}, {j}]')
            require(snapshot(order) == fingerprint, 'input files changed')
            read_progress(log.read_text(), order, i, j, True)
            temp = done.with_suffix('.tmp')
            temp.write_text(f'{j} {digest(log)}\n')
            temp.replace(done)
        logs.append(log)
        i = j
    combined = ''.join(p.read_text() for p in logs)
    require(snapshot(order) == fingerprint, 'inputs changed during the run')
    read_progress(combined, order, start, args.until)
    (work/'transcript.log').write_text(combined)
    if start == 0 and args.until == SIZE:
        full_report(combined, order)
        print('Segmented kernel replay complete.', stamp())
    else:
        print(f'Partial replay only ({start}, {args.until}].', stamp())


if __name__ == '__main__':
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--resume', type=Path, help='previous local working directory')
    arg.add_argument('--width', type=int, default=18, help='modules per interval')
    arg.add_argument('--after', type=int, default=0, help='skip this many modules (partial check)')
    arg.add_argument('--until', type=int, default=SIZE, help='last module number to verify')
    arg.add_argument('--inspect', type=Path, help='check an existing complete transcript only')
    arg.add_argument('--inventory', type=Path, default=Path('verification/order.txt'))
    opts = arg.parse_args()
    if opts.inspect:
        full_report(opts.inspect.read_text(), inventory(opts.inventory.read_text()))
    else:
        require(0 <= opts.after < opts.until <= SIZE and opts.width > 0, 'invalid range')
        run(opts)
