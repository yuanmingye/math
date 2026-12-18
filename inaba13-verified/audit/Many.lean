import Inaba13.Many.Main
import Lean

/-! Check the stronger result with a type involving only Mathlib names. -/
example :
    ∀ p : Fin 13 → EuclideanSpace ℝ (Fin 2),
      ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ 13 ∧
        (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 + 1/10000000 ≤ dist a b) ∧
        (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
        ∀ i, ∃ c ∈ C, dist (p i) c < 1 - 1/20000000 :=
  @Inaba13.Many.plane

open Inaba13
#check Four.both
#print Many.points
#print Many.active
#print Many.mark
#check Many.surplus
#check Many.simultaneous
#check Many.refund
#check Many.degree_bound
#check Many.main_bound
#check Many.near_mean
#check Many.moment
#check Many.probability
#check Many.one_group
#check Many.close_group
#check Many.direct_sampler
#check Many.sampler
#check Many.repeated
#check Many.cover_plane
#check Many.plane

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 4096

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let estimate := `Inaba13.Fast.all_radii
  let roots := [`Inaba13.Many.plane, `Inaba13.Many.cover_plane,
    `Inaba13.Many.sampler, `Inaba13.Many.repeated, `Inaba13.Many.direct_sampler,
    `Inaba13.Many.probability, `Inaba13.Many.moment,
    `Inaba13.Many.one_group, `Inaba13.Many.close_group]
  for goal in roots do
    let axs ← collectAxioms goal
    for ax in axs do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {goal}"
    logInfo m!"{goal} uses {axs.toList}"
    let mut seen : Std.HashSet Name := {}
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
      if n == estimate then continue
      let some info := env.find? n | throwError "missing constant {n}"
      for dep in info.getUsedConstantsAsSet do
        if !seen.contains dep then pending := dep :: pending
    for banned in [`Inaba13.TableBounds, `Inaba13.thirteen_of_table,
      `Inaba13.RemainingBounds, `Inaba13.LastThree, `Inaba13.Stride.Remaining,
      `Inaba13.thirteen, `Inaba13.thirteen_plane, `Inaba13.cover_plane,
      `Inaba13.cover_with_margin, `Inaba13.thirteen_repaired, `Inaba13.Deep.capped_mean] do
      if seen.contains banned then throwError "{goal} unexpectedly uses {banned}"
    for used in [estimate, `Inaba13.Wide.inside, `Inaba13.Wide.ratios, `Inaba13.Fine.base,
        `Inaba13.Four.both, `Inaba13.Many.surplus, `Inaba13.Many.simultaneous,
        `Inaba13.Many.refund, `Inaba13.Many.degree_bound, `Inaba13.Many.main_bound] do
      unless seen.contains used do throwError "{goal} did not use {used}"
    logInfo m!"{goal} reaches the simultaneous correction and {estimate}"
  logInfo "Nine strengthened results passed both dependency and axiom checks."

#print axioms Inaba13.Many.plane
#print axioms Inaba13.Many.probability
#print axioms Inaba13.Many.repeated
