import Inaba13.ConeResult
import Inaba13.StridePlan
import Inaba13.Probability

noncomputable section
namespace Inaba13
open MeasureTheory Finset
open scoped Classical

/-- No table hypotheses, including for the fourth and fifth intervals.
Only the bound required for the probability argument is claimed. -/
theorem small_radius {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/16) :
    circleCorrection r ≤ ceilingPair r := by
  obtain ⟨h0,h1,h2⟩ := first_three
  rcases le_or_gt r (1/8192) with ht|ht
  · exact (tiny_circle hr ht).trans (by unfold ceilingPair; split <;> norm_num)
  have hmin : 0.0129 ≤ ceilingPair r := by unfold ceilingPair; split <;> norm_num
  by_cases e0 : r ≤ 1/2048
  · apply le_trans (h0.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    norm_num; exact le_trans (by norm_num) hmin
  by_cases e1 : r ≤ 1/512
  · apply le_trans (h1.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    norm_num; exact le_trans (by norm_num) hmin
  by_cases e2 : r ≤ 1/128
  · apply le_trans (h2.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    norm_num; exact le_trans (by norm_num) hmin
  exact (Cone.circle (by linarith) hu).trans hmin

/-- A three-row version that keeps the older mesh. -/
def LastThree : Prop :=
  RingBounds 2048 128 4032 129000 ∧
  RingBounds 8192 16128 16640 193000 ∧
  RingBounds 2048 4160 98304 129000

theorem annulus_of_last_three (h : LastThree) : AnnulusEstimate := by
  obtain ⟨h5,h6,h7⟩ := h
  intro r hr hu
  rcases le_or_gt r (1/16) with h|h
  · exact small_radius (by linarith) h
  have hmin : 0.0129 ≤ ceilingPair r := by unfold ceilingPair; split <;> norm_num
  by_cases e5 : r ≤ 63/32
  · apply le_trans (h5.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    exact le_trans (by norm_num) hmin
  by_cases e6 : r ≤ 65/32
  · apply le_trans (h6.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    have hc : critical r := ⟨by linarith,e6⟩
    unfold ceilingPair
    rw [if_pos hc]
    norm_num
  · apply le_trans (h7.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    exact le_trans (by norm_num) hmin


theorem annulus_from_blocks (h : ∀ a ∈ Stride.plan, a.Valid → a.v.Sums) :
    AnnulusEstimate := by
  intro r hr hu
  rcases le_or_gt r (1/16) with hs|hs
  · exact small_radius (by linarith) hs
  exact Stride.from_valid h hs hu

theorem annulus_of_stride (h : Stride.Remaining) : AnnulusEstimate :=
  annulus_from_blocks (fun a ha _ => h a ha)

theorem annulus_of_tables (h : Stride.Tables) : AnnulusEstimate :=
  annulus_from_blocks (fun a ha hv => Stride.Block.checked_sums hv.1 (h a ha))

theorem annulus_of_partitions (h : Stride.Partitions) : AnnulusEstimate :=
  annulus_from_blocks (fun a ha hv => Stride.Block.checked_sums hv.1
    (Stride.Block.partitions_checked hv.1 (Stride.Job.small hv) (h a ha)))

variable {ι : Type*} [Fintype ι]

theorem probability_of_stride (h : Stride.Remaining) (p : ι → ℂ) (hp : Function.Injective p)
    (hd : ∀ i j, dist (p i) (p j) ≤ 48) (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ 13) :
    0.006 < uniform.real (goodAngles p) ∧ 0 < sample.real (goodTrials p) := by
  have he := good_angles_of_pair_estimate (pair_of_annulus (annulus_of_stride h)) p hp hd hn hm
  exact ⟨he,joint_positive_of_angles p (by linarith)⟩

end Inaba13
