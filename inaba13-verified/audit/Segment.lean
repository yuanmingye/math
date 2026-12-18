import Lean
import Lean.Replay

/-!
Kernel replay for one consecutive interval (first, last], with 1-based
module numbers. A checkpoint imports the preceding modules, never one
of the modules scheduled for this interval or any subsequent module.
The driver verifies the immutable input hashes and complete coverage.
A suffix alone is not a verification of the whole project.
-/
open Lean

deriving instance BEq for InductiveVal

private def matchesEarlier : ConstantInfo → ConstantInfo → Bool
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .inductInfo a, .inductInfo b => a == b
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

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

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw <| IO.userError "expected two module boundaries"
  let some first := a.toNat? | throw <| IO.userError "bad first boundary"
  let some last := b.toNat? | throw <| IO.userError "bad last boundary"
  initSearchPath (← findSysroot)
  let start ← IO.monoMsNow
  let orig ← importModules roots {} 0
  let mut deps : Array Import := #[]
  let mut earlier : Array Name := #[]
  let mut total := 0
  for mod in orig.header.modules, data in orig.header.moduleData do
    if !project mod.module then continue
    total := total + 1
    if total ≤ first then earlier := earlier.push mod.module
    for imp in data.imports do
      if !project imp.module && !deps.any (·.module == imp.module) then
        deps := deps.push imp
  unless total == 451 && first < last && last ≤ total do
    throw <| IO.userError s!"bad segment ({first}, {last}] of {total}"
  for mod in earlier do deps := deps.push { module := mod }
  let mut checked ← importModules deps {} 0
  let got := (checked.header.modules.filter (fun m => project m.module)).map (·.module)
  unless got == earlier do
    throw <| IO.userError "unexpected modules in the preceding environment"
  for goal in required do
    if first == 0 && checked.contains goal then
      throw <| IO.userError s!"goal already in external base: {goal}"
  let out ← IO.getStdout
  out.putStrLn s!"Replay segment ({first}, {last}] of {total}. Exact preceding module list confirmed."
  out.flush
  let mut count := 0
  let mut size := 0
  let mut priorSize := 0
  for mod in orig.header.modules, data in orig.header.moduleData do
    if !project mod.module then continue
    if count == last then break
    if count < first then
      for ci in data.constants do
        let some prev := checked.find? ci.name |
          throw <| IO.userError s!"missing earlier declaration: {ci.name}"
        unless matchesEarlier prev ci do throw <| IO.userError s!"earlier declaration differs: {ci.name}"
        priorSize := priorSize + 1
      count := count + 1
      continue
    if count == first then
      out.putStrLn s!"Previous {priorSize} declaration entries compared with proof inputs."
      out.flush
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
  unless count == last do throw <| IO.userError "incomplete interval"
  if last == total then
    for goal in required do
      unless checked.contains goal do throw <| IO.userError s!"missing result: {goal}"
      out.putStrLn s!"checked {goal}"
  out.putStrLn s!"Segment OK ({first}, {last}]: {last-first} modules, {size} declarations."
