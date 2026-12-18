#!/usr/bin/env python3
"""Test the transcript checker on a real, fully replayed run or prefix."""
from pathlib import Path
import sys
import replay

plan = replay.inventory(Path('verification/order.txt').read_text())
raw = Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else Path('verification/replay.log').read_text()
n = len(replay.LINE.findall(raw))
replay.require(n >= 2, 'too few lines to test')
replay.read_progress(raw, plan, 0, n)
x, y = [m.group(0) for m in list(replay.LINE.finditer(raw))[:2]]
for name, bad in [
    ('missing module',raw.replace(x,'',1)),
    ('duplicated module',raw.replace(y,x,1)),
    ('wrong declaration count',raw.replace(x,x.replace(' declarations','0 declarations'),1)),
    ('unexpected module name',raw.replace(x,x.replace('Inaba13.', 'Unrelated.'),1)),
    ('earlier error', 'error: interrupted\n'+raw)
]:
    try:
        replay.read_progress(bad, plan, 0, n)
    except SystemExit:
        print('Rejected:',name)
    else:
        raise AssertionError(name)
print('All five mutations rejected. Input modules:',n)
