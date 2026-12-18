import Lean
import Lean.Replay

/-!
Recheck every declaration from the Inaba13 modules in dependency order.
The second environment starts with just the external libraries. Each step
passes its declarations to Lean's kernel with `Environment.replay`. The
original environment supplies the proof terms only.
-/
open Lean

private def roots : Array Import := #[{ module := `Inaba13 }]

private def required : List Name :=
  [`Inaba13.thirteen, `Inaba13.thirteen_plane, `Inaba13.cover_le_thirteen, `Inaba13.thirteen_probability,
   `Inaba13.thirteen_moment, `Inaba13.Deep.both, `Inaba13.Deep.rows,
   `Inaba13.Deep.capped_mean, `Inaba13.Deep.low_probability,
   `Inaba13.cover_with_margin, `Inaba13.probability_with_margin,
   `Inaba13.thirteen_grouped, `Inaba13.thirteen_sampler, `Inaba13.cover_plane,
   `Inaba13.thirteen_repaired, `Inaba13.thirteen_repeated, `Inaba13.Repeat.probability,
   `Inaba13.thirteen_grid, `Inaba13.thirteen_solve, `Inaba13.thirteen_rational,
   `Inaba13.Repair.probability, `Inaba13.Repair.grouped, `Inaba13.Repair.move, `Inaba13.Repair.loss_bound,
   `Inaba13.Witness.sound, `Inaba13.Witness.counted, `Inaba13.Witness.check_iff, `Inaba13.Witness.bounded,
   `Inaba13.Groups.coupled, `Inaba13.Groups.realized, `Inaba13.Margin.sample_clear,
   `Inaba13.Joint.average, `Inaba13.Joint.arbitrary,
   `Inaba13.Fine.base, `Inaba13.Wide.count, `Inaba13.Wide.cost_total, `Inaba13.small_radius,
   `Inaba13.Fast.hex_error, `Inaba13.Fast.pay_sound, `Inaba13.Fast.Prepared.sums, `Inaba13.Fast.counts,
   `Inaba13.Fast.connected, `Inaba13.Fast.all_radii]

private def project (n : Name) : Bool := (`Inaba13).isPrefixOf n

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
  let mut checked ← importModules deps {} 0
  if checked.header.modules.any (fun m => project m.module) then
    throw <| IO.userError "unexpected project module in the base environment"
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
  out.putStrLn s!"Kernel replay OK: {count} project modules, {size} declarations."
