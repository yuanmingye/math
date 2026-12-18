import Lean

/-! Independent inventory. Include all entries, even a theorem generated
in two sibling modules. Replay checks equality before discarding duplicates. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Inaba13 }] {} 0
  let mut n := 0
  let mut total := 0
  let mut seen : Std.HashSet Name := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless (`Inaba13).isPrefixOf m.module do continue
    n := n + 1
    let before := seen.size
    for ci in data.constants do seen := seen.insert ci.name
    IO.println s!"{n} {m.module} {data.constants.size} {seen.size - before}"
    total := total + data.constants.size
  IO.println s!"total {n} {total} {seen.size}"
