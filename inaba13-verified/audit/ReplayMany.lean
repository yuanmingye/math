import Lean
import Lean.Replay

/-!
Recheck the four new modules of Inaba13.Many in dependency order.
The second environment starts with the base project (separately replayed by Replay.lean). Each step
passes its declarations to Lean's kernel with `Environment.replay`. The
original environment supplies the proof terms only.
-/
open Lean

private def roots : Array Import := #[{ module := `Inaba13.Many.Main }]

private def required : List Name :=
  [`Inaba13.Four.both, `Inaba13.Many.surplus, `Inaba13.Many.simultaneous,
   `Inaba13.Many.refund, `Inaba13.Many.degree_bound, `Inaba13.Many.main_bound,
   `Inaba13.Many.near_mean, `Inaba13.Many.moment, `Inaba13.Many.probability,
   `Inaba13.Many.one_group, `Inaba13.Many.close_group,
   `Inaba13.Many.direct_sampler, `Inaba13.Many.sampler, `Inaba13.Many.repeated,
   `Inaba13.Many.cover_plane, `Inaba13.Many.plane]

private def project (n : Name) : Bool := (`Inaba13.Many).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let start ← IO.monoMsNow
  let orig ← importModules roots {} 0
  let mut deps : Array Import := #[]
  let mut total := 0
  for mod in orig.header.modules, data in orig.header.moduleData do
    if !project mod.module then continue
    total := total + 1
    for imp in data.imports do
      if !project imp.module && !deps.any (·.module == imp.module) then
        deps := deps.push imp
  unless total == 4 do throw <| IO.userError "expected four extension modules"
  let mut checked ← importModules deps {} 0
  if checked.header.modules.any (fun m => project m.module) then
    throw <| IO.userError "unexpected extension module in the base environment"
  for goal in required do
    if checked.contains goal then throw <| IO.userError s!"goal already in base: {goal}"
  let mut count := 0
  let mut size := 0
  let out ← IO.getStdout
  for mod in orig.header.modules, data in orig.header.moduleData do
    if !project mod.module then continue
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"unsafe or partial declaration: {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"new axiom: {ci.name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"placeholder in: {ci.name}"
      -- Two sibling modules can independently generate the very same
      -- equation theorem (e.g. radial.eq_1). Check both type and proof.
      if let some prev := checked.find? ci.name then
        if let .thmInfo a := ci then
          if let .thmInfo b := prev then
            if a == b then continue
        throw <| IO.userError s!"conflicting declaration: {ci.name}"
      if cs.contains ci.name then
        throw <| IO.userError s!"duplicate within one module: {ci.name}"
      cs := cs.insert ci.name ci
    checked ← Environment.replay cs checked
    for (n, _) in cs do
      unless checked.contains n do throw <| IO.userError s!"not replayed: {n}"
    size := size + cs.size
    count := count + 1
    let dt := ((← IO.monoMsNow) - start) / 1000
    out.putStrLn s!"[{count}/{total}] {mod.module} ({cs.size} declarations, {dt} s)"
    out.flush
  for goal in required do
    unless checked.contains goal do throw <| IO.userError s!"missing result: {goal}"
    out.putStrLn s!"checked {goal}"
  out.putStrLn s!"Extension kernel replay OK: {count} extension modules, {size} declarations."
