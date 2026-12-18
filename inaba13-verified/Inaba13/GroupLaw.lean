import Inaba13.ComponentPlan
import Inaba13.LocalChance

/-! One uniform angle per block, with arbitrary dependence among angles.
Translations are independent of the angles and of one another. -/
noncomputable section
namespace Inaba13.Groups
open MeasureTheory Margin Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable (B : Finset (Finset ℂ)) {A : Type*} [MeasurableSpace A]

def shifts : Measure (B → Shift) := Measure.pi fun _ : B => square
instance : IsProbabilityMeasure (shifts B) := by unfold shifts; infer_instance

namespace Test

variable (E : Finset ℂ → Set Ω) (he : ∀ s, MeasurableSet (E s))

def slice (s : Finset ℂ) (t : ℝ) := {v : Shift | (t,v) ∈ E s}
def chance (s : Finset ℂ) (t : ℝ) := square.real (slice E s t)

include he in
lemma slice_meas (s : Finset ℂ) (t : ℝ) : MeasurableSet (slice E s t) :=
  (measurable_const.prodMk measurable_id) (he s)

include he in
lemma mean_chance (s : Finset ℂ) : Integrable (chance E s) uniform ∧
    (∫ t, chance E s t ∂uniform) = sample.real (E s) := by
  have hi : Integrable ((E s).indicator (1 : Ω → ℝ)) sample :=
    (integrable_const _).indicator (he s)
  have h (t : ℝ) : (∫ v, (E s).indicator (1 : Ω → ℝ) (t,v) ∂square) =
      chance E s t := integral_indicator_one (slice_meas E he s t)
  rw [← funext h]
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans (integral_indicator_one (he s))⟩

variable (ht : ∀ (s : Finset ℂ) (t : ℝ), s.card ≤ 10 → 0.75 ^ s.card ≤ chance E s t)

def allPass (θ : B → A → ℝ) : Set (A × (B → Shift)) :=
  {u | ∀ i, (θ i u.1, u.2 i) ∈ E i.val}

variable {B} {μ : Measure A} [IsProbabilityMeasure μ] {θ : B → A → ℝ}

include he in
omit [IsProbabilityMeasure μ] in
lemma allPass_meas (hθ : ∀ i, MeasurePreserving (θ i) μ uniform) :
    MeasurableSet (allPass B E θ) := by
  unfold allPass
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact (((hθ i).measurable.comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)) (he i.val)

include he in
omit [MeasurableSpace A] in
lemma product_slice (θ : B → A → ℝ) (a : A) :
    (∫ v, (allPass B E θ).indicator (1 : (A × (B → Shift)) → ℝ) (a,v) ∂shifts B) =
      ∏ i : B, chance E i.val (θ i a) := by
  let H := {v : B → Shift | (a,v) ∈ allPass B E θ}
  have hm : MeasurableSet H := by
    change MeasurableSet {v : B → Shift | ∀ i, (θ i a,v i) ∈ E i.val}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (show Measurable (fun v : B → Shift => v i) from measurable_pi_apply i) (slice_meas E he i.val (θ i a))
  have he : H = Set.univ.pi (fun i : B => slice E i.val (θ i a)) := by
    ext v
    simp [H,allPass,Set.mem_pi,slice]
  change (∫ v, H.indicator (1 : (B → Shift) → ℝ) v ∂shifts B) = _
  rw [integral_indicator_one hm,he,Measure.real,shifts,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

include ht in
omit [MeasurableSpace A] in
lemma main_slice (θ : B → A → ℝ) (a : A) (i : B)
    (hj : ∀ j ∈ univ.erase i, j.val.card ≤ 10)
    (hn : (∑ j ∈ univ.erase i, j.val.card) ≤ 13-i.val.card) :
    0.75 ^ (13 - i.val.card) * chance E i.val (θ i a) ≤
      ∏ j : B, chance E j.val (θ j a) := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.75) (by norm_num) hn
  apply h.trans
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => by positivity)
    (fun j h' => ht j.val (θ j a) (hj j h'))

include he ht in
lemma coupled_lower (hθ : ∀ i, MeasurePreserving (θ i) μ uniform)
    (i : B) (hj : ∀ j ∈ univ.erase i, j.val.card ≤ 10)
    (hn : (∑ j ∈ univ.erase i, j.val.card) ≤ 13-i.val.card) :
    0.75 ^ (13 - i.val.card) * sample.real (E i.val) ≤
      (μ.prod (shifts B)).real (allPass B E θ) := by
  let R := allPass B E θ
  have hm := allPass_meas E he hθ
  have hi : Integrable (R.indicator (1 : (A × (B → Shift)) → ℝ)) (μ.prod (shifts B)) :=
    (integrable_const _).indicator hm
  obtain ⟨hg,hgE⟩ := mean_chance E he i.val
  have hu := (hθ i).integrable_comp_of_integrable hg
  have he' : (∫ a, chance E i.val (θ i a) ∂μ) = sample.real (E i.val) := by
    rw [← hgE,← (hθ i).map_eq]
    exact (integral_map (hθ i).measurable.aemeasurable
      (by rw [(hθ i).map_eq]; exact hg.aestronglyMeasurable)).symm
  have ha := integral_mono (hu.const_mul (0.75 ^ (13 - i.val.card))) hi.integral_prod_left
    (fun a => (main_slice E ht θ a i hj hn).trans (product_slice E he θ a).symm.le)
  rw [integral_const_mul,← integral_prod _ hi] at ha
  unfold R at ha
  simp only [Function.comp_apply,he',integral_indicator_one hm] at ha
  exact ha

end Test
end Inaba13.Groups
