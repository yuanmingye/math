import Inaba13

/-! Keep the actual statements and the axiom list side by side.
Logical hypotheses are visible in the statements, not the axiom list. -/
/- Public contracts use only Mathlib names in their statements.
A new premise or a weakened conclusion breaks these assignments. -/
example :
    ∀ p : Fin 13 → EuclideanSpace ℝ (Fin 2),
      ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ 13 ∧
        (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
        ∀ i, ∃ c ∈ C, dist (p i) c < 1 :=
  @Inaba13.thirteen_plane

example :
    ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.card ≤ 13 →
      ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ s.card ∧
        (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 + 1/10000000 ≤ dist a b) ∧
        (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
        ∀ x ∈ s, ∃ c ∈ C, dist x c < 1 - 1/20000000 :=
  @Inaba13.cover_plane

open Inaba13
#print DiskCover13
#print Deep.cap
#print Deep.low
#check Deep.both
#check Deep.rows
#check Deep.capped_mean
#check Deep.low_probability
#print axioms Deep.both
#check Inaba13.thirteen_moment
#print axioms Inaba13.thirteen_moment
#print goodAngles
#print goodTrials
#print Margin.safeTrials
#print Margin.radius
#check Inaba13.cover_with_margin
#check Inaba13.probability_with_margin
#print axioms Inaba13.cover_with_margin
#print axioms Inaba13.probability_with_margin
#check Inaba13.thirteen
#check Inaba13.thirteen_plane
#check Inaba13.cover_le_thirteen
#check Inaba13.thirteen_probability
#print axioms Inaba13.thirteen
#print axioms Inaba13.thirteen_plane
#print axioms Inaba13.cover_le_thirteen
#print axioms Inaba13.thirteen_probability

#print Groups.Plan
#print Groups.pass
#print Groups.Bounds
#print Groups.successful
#print Margin.Clear
#check Groups.hit_mean
#check Groups.union_bound
#check Groups.coupled
#check Groups.realized
#check Margin.sample_clear
#check Inaba13.cover_plane
#check Inaba13.thirteen_grouped
#check Inaba13.thirteen_sampler
#print axioms Inaba13.cover_plane
#print axioms Inaba13.thirteen_grouped
#print axioms Inaba13.thirteen_sampler

#print Repair.ready
#print Repair.valid
#print Joint.rho
#print Repair.Corrected
#print Repair.Clear
#print Groups.Test.allPass
#check Repair.loss_bound
#check Repair.move
#check Repair.probability
#check Repair.grouped
#check Inaba13.thirteen_repaired
#print Repeat.iid
#print Repeat.hit
#print Repeat.good
#print Repeat.draw
#check Repeat.probability
#check Inaba13.thirteen_repeated
#print axioms Inaba13.thirteen_repeated
#print Witness.Geometry
#print Witness.check
#print Witness.scale
#print Witness.decode
#print Witness.grid
#print Witness.hit
#print Witness.apart
#check Witness.check_iff
#check Witness.sound
#check Witness.counted
#check Witness.bounded
#check Inaba13.thirteen_grid
#check Inaba13.thirteen_solve
#check Inaba13.thirteen_rational
#print axioms Inaba13.thirteen_repaired
#print axioms Inaba13.thirteen_grid
#print axioms Inaba13.thirteen_solve
#print axioms Inaba13.thirteen_rational
#print axioms Witness.sound
#print axioms Witness.counted

#check Joint.guard
#check Joint.four
#check Joint.transfer_mass
#check Joint.prize_bound
#check Joint.pointwise
#check Joint.average
#check Joint.quantitative
#check Joint.arbitrary
#print axioms Joint.average
#print Wide.Estimate
#print Wide.ceiling
#check Fine.numeric
#check Fine.base
#check Wide.count
#check Wide.expected
#check Wide.cost_total
#check Fast.sandwich
#check Fast.pay_sound
#check Fast.Certified.good
#check Fast.position
#check Fast.hex_error
#print axioms Fast.hex_error
#check Fast.MassTree.valid
#check Fast.Prepared.sums
#check Fast.connected
#check Fast.counts
#check Fast.all_radii
#print axioms Fast.connected
#print axioms Fast.counts
#print axioms Fast.pay_sound
#print axioms Fast.all_radii
#print axioms Fine.numeric
#print axioms Fine.base
#print axioms Wide.count
#print axioms Wide.cost_total
#print axioms Fast.weights3_valid
#print axioms Fast.sums12

/- A count of summands, without making a claim about wall-clock time.
The five original rows below already use 12-fold symmetry. -/
example :
    let oldCount :=
      2*512*(512-128) + 2*256*(256-128) + 2*4032*(4032-128) +
      2*16640*(16640-16128) + 2*98304*(98304-4160)
    let newCount := (Fast.jobs.map (fun a => a.v.n*(2*a.v.K))).sum
    711*newCount < oldCount ∧ oldCount < 712*newCount := by
  dsimp only
  rw [Stride.old_size, Fast.counts.2]
  decide +kernel

set_option maxHeartbeats 0 in
/- Turn an unexpected axiom dependency into a nonzero exit status. -/
open Lean in
run_cmd do
  let expected := [`propext, `Classical.choice, `Quot.sound]
  for goal in [`Inaba13.thirteen, `Inaba13.thirteen_plane, `Inaba13.thirteen_probability,
               `Inaba13.cover_le_thirteen, `Inaba13.Fast.all_radii, `Inaba13.thirteen_moment,
               `Inaba13.cover_with_margin, `Inaba13.probability_with_margin,
               `Inaba13.cover_plane, `Inaba13.thirteen_grouped, `Inaba13.thirteen_sampler,
               `Inaba13.thirteen_repaired, `Inaba13.thirteen_repeated, `Inaba13.thirteen_grid, `Inaba13.thirteen_solve,
               `Inaba13.thirteen_rational, `Inaba13.Witness.sound, `Inaba13.Witness.counted] do
    for ax in (← collectAxioms goal) do
      unless expected.contains ax do
        throwError "Unexpected axiom {ax} in {goal}"
  logInfo "Axiom check passed for all eighteen checked results."

/- Old conditional routes and component lemmas. -/
#print TableBounds
#print RingBounds
#print meshSum
#print envelopeMean
#print envelope
#check Inaba13.base_bound
#check Inaba13.tiny_circle
#check Inaba13.edge_bound
#check Inaba13.noShift_total
#check Inaba13.pair_mean
#check Inaba13.mesh_upper
#check Inaba13.rounding_slack
#check Inaba13.certify_ring
#check Inaba13.cover_of_table
#check Inaba13.probability_of_table
#check Inaba13.thirteen_of_table
#print axioms Inaba13.base_bound
#print axioms Inaba13.tiny_circle
#print axioms Inaba13.mesh_upper
#print axioms Inaba13.certify_ring
#print axioms Inaba13.probability_of_table
#print axioms Inaba13.thirteen_of_table
#print RemainingBounds
#print Fixed.Checks
#print Fixed.Row
#print Fixed.EntryBounds
#print Fixed.SumBounds
#check Short.major_int
#check Short.mean_pair
#check first_three
#check table_iff_remaining
#check meshSum_sector
#check Fixed.sample_snaps
#check Fixed.rep_ok
#check Fixed.table_of_checks
#check thirteen_of_remaining
#check thirteen_of_checks
#print axioms first_three
#print axioms table_iff_remaining
#print axioms meshSum_sector
#print axioms Fixed.sample_snaps
#print axioms Fixed.rep_ok
#print axioms Fixed.table_of_checks
#print axioms thirteen_of_remaining
#print axioms thirteen_of_checks
#print Area.Partitions
#print Area.PartitionRow
#print Area.Cell
#check Area.mean_upper
#check Area.Cut.slice_le
#check Area.possible_copy
#check Area.g_integral
#check Area.Parts.sound
#check Area.midpoint_cell
#check Area.midpoint_bound
#check Area.row_six_block
#check Area.row_eight_blocks
#check Area.InWindow.bound
#print axioms Area.InWindow.bound
#check Area.table_of_partitions
#check thirteen_of_partitions
#print axioms Area.Parts.sound
#print axioms Area.midpoint_bound
#print axioms thirteen_of_partitions

#print Cone.Verified
#check Cone.certified
#check Cone.Verified.sound
#check Cone.cell
#check Cone.circle
#check small_radius
#print LastThree
#check thirteen_of_last_three
#print Stride.plan
#print Stride.Block.Sums
#print Stride.Remaining
#print Stride.Block.Checked
#print Stride.Block.Entry
#print Stride.Block.Mass
#check Stride.size
#check Stride.old_size
#check Stride.connected
#check Stride.Block.displacement
#check Stride.Block.checked_sums
#check probability_of_stride
#check thirteen_of_stride
#check thirteen_of_stride_tables
#check thirteen_of_stride_partitions
#print axioms Cone.certified
#print axioms Cone.Verified.sound
#print axioms Cone.cell
#print axioms Cone.circle
#print axioms small_radius
#print axioms thirteen_of_last_three
#print axioms Stride.connected
#print axioms Stride.size
#print axioms Stride.Block.checked_sums
#print axioms probability_of_stride
#print axioms thirteen_of_stride
#print axioms thirteen_of_stride_tables
#print axioms thirteen_of_stride_partitions
#print Reflect.accepts
#print Reflect.chargeAt
#check Stride.verify_iff
#check Stride.table_of_bytes
#check Reflect.local_sound
#check Reflect.row_parts
#check Reflect.check_sound
#check Reflect.makeTable_sound
#check Reflect.sound
#check Reflect.origin_test
#check Reflect.origin_weight
#check Reflect.mid_test
#check Reflect.mid_weight
#check thirteen_of_book
#print axioms Stride.verify_iff
#print axioms Reflect.origin_test
#print axioms Reflect.mid_test
#print axioms Reflect.check_sound
#print axioms Reflect.sound
#print axioms thirteen_of_book
