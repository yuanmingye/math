import Inaba13.GroupLaw
import Inaba13.RepairChance

/-! One independent shift per block.  The rotations can be identical,
independent, or have any joint law with the right marginals. -/
noncomputable section
namespace Inaba13.Repair
open MeasureTheory Groups Joint Finset
open scoped Classical
set_option maxHeartbeats 1700000

def attempt (s : Finset ℂ) := accepted (fun i : s => i.val)
lemma attempt_meas (s : Finset ℂ) : MeasurableSet (attempt s) := accepted_meas _

lemma ten (s : Finset ℂ) (t : ℝ) (hn : s.card ≤ 10) :
    0.75 ^ s.card ≤ Test.chance attempt s t := by
  let y (i : s) := rot t * i.val
  let J := (Test.slice attempt s t).indicator (1 : Shift → ℝ)
  let G := (slice s 1 t).indicator (1 : Shift → ℝ)
  have hm := Test.slice_meas attempt attempt_meas s t
  have hg := slice_meas s 1 t
  have hi : Integrable J square := (integrable_const _).indicator hm
  have hu : Integrable G square := (integrable_const _).indicator hg
  obtain ⟨hl,hb⟩ := losses_le y (by rw [Fintype.card_coe]; omega)
  have hp (p : Shift) : G p ≤ J p + losses y (chart p.1 p.2) := by
    have hn' : 0 ≤ J p := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hh := losses_nn y (chart p.1 p.2)
    unfold G
    by_cases he : p ∈ slice s 1 t
    · rw [Set.indicator_of_mem he,Pi.one_apply]
      rcases le_or_gt 1 (losses y (chart p.1 p.2)) with hk|hk
      · exact hk.trans (le_add_of_nonneg_left hn')
      have hs : chart p.1 p.2 ∈ success y := by
        intro j
        rw [add_comm]
        exact he _ j.property
      have ha : p ∈ Test.slice attempt s t := free y _ hk hs
      unfold J
      rw [Set.indicator_of_mem ha,Pi.one_apply]
      exact le_add_of_nonneg_right hh
    rw [Set.indicator_of_notMem he]
    exact add_nonneg hn' hh
  have hs := integral_mono hu (hi.add hl) hp
  rw [integral_add' hi hl] at hs
  unfold G J at hs
  rw [integral_indicator_one hg,integral_indicator_one hm] at hs
  have ht := union_bound s 1 t Margin.smaller.le
  rw [Fintype.card_coe] at hb
  change chance s 1 t ≤ Test.chance attempt s t + _ at hs
  have hx : (0.75:ℝ)^s.card ≤ 1 - 0.094*s.card - (s.card:ℝ)*0.0002602 := by
    generalize s.card = n at hn ⊢
    interval_cases n <;> norm_num
  linarith only [hs,ht,hb,hx]

lemma allowance (est : Wide.Estimate) (s : Finset ℂ) (hd : Small s) (hn : s.card ≤ 13) :
    0.0029574 < 0.75 ^ (13 - s.card) * sample.real (attempt s) := by
  by_cases hu : s.card ≤ 10
  · obtain ⟨hi,he⟩ := Test.mean_chance attempt attempt_meas s
    have hm := integral_mono (integrable_const _) hi (fun t => ten s t hu)
    rw [integral_const,he] at hm
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hm
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hm (by positivity :
      (0:ℝ) ≤ 0.75^(13-s.card)))
    rw [← pow_add,Nat.sub_add_cancel hn]
    norm_num
  let p := fun i : s => i.val
  have hp : ∀ i j, dist (p i) (p j) ≤ 48 := fun i j => hd _ i.property _ j.property
  have hm : Fintype.card s ≤ 13 := by rwa [Fintype.card_coe]
  have hs : 2 ≤ Fintype.card s := by rw [Fintype.card_coe]; omega
  by_cases h₁ : s.card = 13
  · simpa [h₁,attempt,p] using probability p est Subtype.val_injective hp hs hm
  have h := average p hm
  have hle := Deep.cap_le p
  have he := (Wide.expected_le p est Subtype.val_injective hp).trans_lt
    (Wide.cost_twelve p hs (by rw [Fintype.card_coe]; omega))
  have hpos : (0:ℝ) < ((Fintype.card s - 1 : ℕ):ℝ) := by
    exact_mod_cast (show 0 < Fintype.card s - 1 by omega)
  have hg : 0.056 < sample.real (accepted p) := by
    by_contra! h'
    nlinarith only [he,h,hpos,h',hle]
  have hh : (0.75:ℝ)^2 ≤ 0.75^(13-s.card) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact lt_of_lt_of_le (by norm_num : (0.0029574:ℝ) < 0.75^2*0.056)
    (mul_le_mul hh hg.le (by norm_num) (by positivity))

variable {s : Finset ℂ} {B : Finset (Finset ℂ)} {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {θ : B → A → ℝ}

theorem grouped (est : Wide.Estimate) (plan : Plan s B) (hs : s.card ≤ 13)
    (hθ : ∀ i, MeasurePreserving (θ i) μ uniform) :
    0.0029574 < (μ.prod (shifts B)).real (Test.allPass B attempt θ) := by
  obtain ⟨i,hi,hj,hn⟩ := plan.main hs
  exact (allowance est i.val (plan.small _ i.property) hi).trans_le
    (Test.coupled_lower attempt attempt_meas ten hθ i hj hn)

end Inaba13.Repair
