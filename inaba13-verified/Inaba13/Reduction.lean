import Inaba13.Average
import Inaba13.Split

/-! Reduction to an explicit scalar inequality. No bound on the scalar
integral is postulated here. A proof of the bound is a theorem argument. -/
noncomputable section
namespace Inaba13
open MeasureTheory Finset
open scoped Classical

def PairEstimate : Prop := ∀ r : ℝ, 0 < r → r ≤ 48 → radialMean r ≤ budget r

variable {ι : Type*} [Fintype ι]

def goodAngles (p : ι → ℂ) : Set ℝ :=
  {t | ∃ b : ℂ, ∀ i, gap (rot t * p i + b) < 1}

theorem goodAngles_open (p : ι → ℂ) : IsOpen (goodAngles p) := by
  unfold goodAngles
  rw [Set.setOf_exists]
  apply isOpen_iUnion
  intro b
  rw [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (gap_cont.comp ((rot_cont.mul continuous_const).add continuous_const))
    continuous_const

def trial (p : ι → ℂ) (u : Ω) := totalScore (fun i => place u (p i))

lemma trial_integrable (p : ι → ℂ) : Integrable (trial p) sample := by
  unfold trial totalScore
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_pair (p i) (p j)

lemma trial_integral (p : ι → ℂ) :
    (∫ u, trial p u ∂sample) = ∑ i, ∑ j ∈ others i, radialMean (dist (p i) (p j)) := by
  let row (i : ι) (u : Ω) := ∑ j ∈ others i, pair (p i) (p j) u
  have hrow : ∀ i ∈ univ, Integrable (row i) sample := fun i _ =>
    integrable_finset_sum _ fun j _ => integrable_pair (p i) (p j)
  refine (integral_finset_sum univ hrow).trans ?_
  apply sum_congr rfl
  intro i _
  unfold row
  refine (integral_finset_sum (others i) (f := fun j => pair (p i) (p j))
    (fun j _ => integrable_pair _ _)).trans ?_
  exact sum_congr rfl fun j _ => pair_mean _ _

lemma lower_by_bad_angles (p : ι → ℂ) (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ 13) :
    ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 - uniform.real (goodAngles p)) ≤
      ∫ u, trial p u ∂sample := by
  let B : Set Ω := (goodAngles p)ᶜ ×ˢ (Set.univ : Set (ℝ × ℝ))
  have hB : MeasurableSet B :=
    (goodAngles_open p).measurableSet.compl.prod MeasurableSet.univ
  have hb : sample.real B = 1 - uniform.real (goodAngles p) := by
    rw [← show uniform.real Set.univ = 1 by simp [Measure.real],
        ← measureReal_compl (μ := uniform) (goodAngles_open p).measurableSet]
    simp only [Measure.real, B, sample, Measure.prod_prod, measure_univ, mul_one]
  let n := ((Fintype.card ι - 1 : ℕ) : ℝ)
  have hint : Integrable (fun u => n * B.indicator (1 : Ω → ℝ) u) sample :=
    ((integrable_const (μ := sample) (1 : ℝ)).indicator hB).const_mul n
  rw [← hb, ← integral_indicator_one (μ := sample) hB, ← integral_const_mul]
  apply integral_mono hint (trial_integrable p)
  intro u
  dsimp only
  by_cases hu : u ∈ B
  · rw [Set.indicator_of_mem hu, Pi.one_apply, mul_one]
    apply noShift_total _ hn hm
    intro b
    by_contra! h
    apply hu.1
    refine ⟨chart u.2.1 u.2.2 + b, fun i => ?_⟩
    rw [← add_assoc]
    exact h i
  · rw [Set.indicator_of_notMem hu, mul_zero]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (score_range _ _).1

/-- Lower bound for the proportion of orientations admitting some translation.
The first inequality in the proof is the unconditional deterministic part. -/
theorem good_angles_of_pair_estimate (est : PairEstimate)
    (p : ι → ℂ) (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.006 < uniform.real (goodAngles p) := by
  have h := lower_by_bad_angles p hn hm
  rw [trial_integral] at h
  have hu := budget_total p hn hm
  have hmid : (∑ i, ∑ j ∈ others i, radialMean (dist (p i) (p j))) ≤
      ∑ i, ∑ j ∈ others i, budget (dist (p i) (p j)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => est _ ?_ (hd i j)
    exact dist_pos.mpr (hp.ne ((mem_others i j).mp hj).symm)
  have hpos : (0:ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
  have hw := lt_of_le_of_lt (h.trans hmid) hu
  by_contra! he
  nlinarith

theorem fits_of_pair_estimate (est : PairEstimate) (s : Finset ℂ)
    (h2 : 2 ≤ s.card) (hn : s.card ≤ 13) (hd : Small s) : Fits s := by
  let p : s → ℂ := fun i => i.val
  have hg := good_angles_of_pair_estimate est p Subtype.val_injective
    (fun i j => hd i i.property j j.property)
    (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe])
  have he : (goodAngles p).Nonempty := by
    by_contra! h
    rw [h] at hg
    norm_num [Measure.real] at hg
  obtain ⟨t,b,hb⟩ := he
  exact ⟨rot t,b,rot_norm t, fun x hx => hb ⟨x,hx⟩⟩

/-- All finite point sets of size at most 13, conditional on the radial estimate. -/
theorem cover_of_pair_estimate (est : PairEstimate) (s : Finset ℂ) (hn : s.card ≤ 13) :
    Covered s := global_of_local (fits_of_pair_estimate est) s hn

end Inaba13
