import Inaba13
import Lean

/-!
Walk the actual proof terms. First stop at the shared estimate so we can
audit each conclusion cheaply; then examine the estimate all the way down.
External modules were imported before the project, so an edge into one of
them cannot lead back to a project declaration.
-/

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 4096

run_cmd do
  let env ← getEnv
  let estimate := `Inaba13.Fast.all_radii
  let roots := [`Inaba13.thirteen_plane, `Inaba13.cover_plane, `Inaba13.thirteen_solve,
    `Inaba13.thirteen_probability, `Inaba13.thirteen_repaired, `Inaba13.thirteen_repeated,
    `Inaba13.thirteen_moment, estimate]
  for goal in roots do
    let mut seen : Std.HashSet Name := {}
    let mut visited : Std.HashSet Name := {}
    let mut pending : List Name := [goal]
    repeat
      let n :: rest := pending | break
      pending := rest
      if seen.contains n then continue
      let some i := env.getModuleIdxFor? n | continue
      let some entry := env.header.modules[i.toNat]? | throwError "no module for {n}"
      let mod := entry.module
      if !(`Inaba13).isPrefixOf mod then continue
      seen := seen.insert n
      visited := visited.insert mod
      if n == estimate && goal != estimate then continue
      let some info := env.find? n | throwError "missing constant {n}"
      for dep in info.getUsedConstantsAsSet do
        if !seen.contains dep then pending := dep :: pending
    for banned in [`Inaba13.TableBounds, `Inaba13.thirteen_of_table,
      `Inaba13.RemainingBounds, `Inaba13.LastThree, `Inaba13.Stride.Remaining] do
      if seen.contains banned then throwError "{goal} uses the legacy premise {banned}"
    if goal != estimate then
      for n in [estimate, `Inaba13.Wide.count, `Inaba13.Wide.cost_total, `Inaba13.Fine.base] do
        unless seen.contains n do throwError "{goal} did not use {n}"
      if goal != `Inaba13.thirteen_plane then
        for n in [`Inaba13.Deep.both, `Inaba13.Deep.rows, `Inaba13.Deep.capped_mean] do
          unless seen.contains n do throwError "{goal} did not use the second-order lemma {n}"
        logInfo m!"{goal} uses the simultaneous two-point correction"
      logInfo m!"{goal} reaches the graph bound, base integral and {estimate}"
    else
      for i in [:48] do
        for stem in ["done", "sums"] do
          let n := Name.str `Inaba13.Fast (stem ++ toString i)
          unless seen.contains n do throwError "unused certificate {n}"
      for i in [:5] do
        let n := Name.str `Inaba13.Fast ("weights" ++ toString i ++ "_valid")
        unless seen.contains n do throwError "unused weights {n}"
      let mut hits : Nat := 0
      for mod in env.header.modules do
        if !(`Inaba13.Checks).isPrefixOf mod.module then continue
        unless visited.contains mod.module do throwError "unused module {mod.module}"
        hits := hits + 1
      unless hits == 329 do throwError "expected 329 numerical modules, found {hits}"
      logInfo m!"{estimate} reaches all {hits} certificate modules via {seen.size} project declarations"
  logInfo "Proof dependency checks passed."
