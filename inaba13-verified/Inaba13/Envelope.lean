import Inaba13.Correction

/-! One two-dimensional integral majorizes all corrections in an entire
displacement ball. The tolerances are inside the predicates, not an
assumption of continuity of an indicator function. -/
noncomputable section
namespace Inaba13
open MeasureTheory
open scoped Classical

def nearBlock (x c : ℂ) (δ : ℝ) : Prop :=
  ∃ k, gap x = ‖x-lat k‖ ∧ 1 ≤ gap (radial (x-lat k)+c) + δ

def envelope (x c : ℂ) (δ : ℝ) : ℝ :=
  if 79/75 < gap x^2 then
    if gap (x+c) ≤ gap x + δ then 0 else -1
  else
    if gap (x+c) ≤ gap x + δ ∧ 1 ≤ gap x ∧ nearBlock x c δ then 12 else 0

def envelopeMean (c : ℂ) (δ : ℝ) :=
  ∫ p, envelope (chart p.1 p.2) c δ ∂square

lemma envelope_integrable_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {x : X → ℂ} (hx : Measurable x)
    (c : ℂ) (δ : ℝ) : Integrable (fun p => envelope (x p) c δ) μ := by
  have hg := gap_cont.measurable.comp hx
  have h1 : MeasurableSet {p | gap (x p+c) ≤ gap (x p)+δ} :=
    measurableSet_le (gap_cont.measurable.comp (hx.add measurable_const)) (hg.add measurable_const)
  have hn : MeasurableSet {p | nearBlock (x p) c δ} := by
    unfold nearBlock
    rw [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro k
    have hsub := hx.sub (measurable_const (a := lat k))
    have he := hsub.div (Complex.measurable_ofReal.comp hsub.norm)
    exact (measurableSet_eq_fun hg hsub.norm).inter (measurableSet_le measurable_const
      ((gap_cont.measurable.comp (he.add measurable_const)).add measurable_const))
  have hm : Measurable (fun p => envelope (x p) c δ) :=
    Measurable.ite (measurableSet_lt measurable_const (hg.pow_const (2:ℕ)))
      (Measurable.ite h1 measurable_const measurable_const)
      (Measurable.ite (h1.inter ((measurableSet_le measurable_const hg).inter hn))
        measurable_const measurable_const)
  apply Integrable.of_bound hm.aestronglyMeasurable 12
  apply Filter.Eventually.of_forall
  intro p
  unfold envelope
  split_ifs <;> norm_num

lemma envelope_integrable (c : ℂ) (δ : ℝ) :
    Integrable (fun p => envelope (chart p.1 p.2) c δ) square := by
  exact envelope_integrable_of_measurable chart_cont.measurable _ _

private lemma perturbed_gap (x : ℂ) {v c : ℂ} {δ : ℝ} (h : ‖v-c‖ ≤ δ) :
    gap (x+v) ≤ gap (x+c)+δ := by
  have ht : gap (x+v) ≤ gap (x+c) + dist (x+v) (x+c) := Metric.infDist_le_infDist_add_dist
  rw [dist_add_left,dist_eq_norm] at ht
  exact ht.trans (by gcongr)

lemma correction_le_envelope (x : ℂ) {v c : ℂ} {δ : ℝ} (h : ‖v-c‖ ≤ δ) :
    correction x v ≤ envelope x c δ := by
  have h1 : gap (x+v) ≤ gap x → gap (x+c) ≤ gap x+δ := by
    intro hv
    have he : ‖c-v‖ ≤ δ := by rwa [norm_sub_rev]
    exact (perturbed_gap x he).trans (by gcongr)
  have h2 : blocked x v → nearBlock x c δ := by
    rintro ⟨k,hk,hb⟩
    exact ⟨k,hk,hb.trans (perturbed_gap _ h)⟩
  rw [correction_cases]
  unfold envelope
  split_ifs <;> first | norm_num <;> tauto

theorem cell_le_envelope {v c : ℂ} {δ : ℝ} (h : ‖v-c‖ ≤ δ) :
    cellCorrection v ≤ envelopeMean c δ := by
  have hi : Integrable (fun p : ℝ × ℝ => correction (chart p.1 p.2) v) square :=
    (integrable_score chart_cont.measurable measurable_const).sub
      (far_integrable chart_cont.measurable)
  exact integral_mono hi (envelope_integrable c δ) (fun _ => correction_le_envelope _ h)

end Inaba13
