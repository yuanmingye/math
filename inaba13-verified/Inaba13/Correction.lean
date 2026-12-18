import Inaba13.Reduction
import Inaba13.TinyGeometry

/-! Splitting the mean into a base probability and a signed correction.
The short-radius estimate below uses no quadrature oracle. -/
noncomputable section
namespace Inaba13
open MeasureTheory
open scoped Classical

/-- This is +12 on a near miss with a blocking neighbour which is no
farther away, -1 on a far miss with a more distant neighbour, and 0 otherwise. -/
def correction (x v : ℂ) := score x v - far x
def cellCorrection (v : ℂ) := ∫ p, correction (chart p.1 p.2) v ∂square
def circleCorrection (r : ℝ) := ∫ t, cellCorrection (rot t * (r:ℂ)) ∂uniform

theorem correction_cases (x v : ℂ) :
    correction x v =
      if 79 / 75 < gap x ^ 2 then
        if gap (x+v) ≤ gap x then 0 else -1
      else
        if gap (x+v) ≤ gap x ∧ 1 ≤ gap x ∧ blocked x v then 12 else 0 := by
  unfold correction score far
  split_ifs <;> first | rfl | norm_num <;> tauto

lemma cellCorrection_eq (v : ℂ) : cellCorrection v = cellMean v - baseMass := by
  have hi : Integrable (fun p : ℝ × ℝ => score (chart p.1 p.2) v) square :=
    integrable_score chart_cont.measurable measurable_const
  have hj : Integrable (fun p : ℝ × ℝ => far (chart p.1 p.2)) square :=
    far_integrable chart_cont.measurable
  unfold cellCorrection correction
  rw [integral_sub hi hj, integral_prod _ hi, integral_prod _ hj]
  rfl

lemma cellMean_integrable (r : ℝ) :
    Integrable (fun t => cellMean (rot t * (r : ℂ))) uniform := by
  let g (p : Ω) := score (chart p.2.1 p.2.2) (rot p.1 * (r : ℂ))
  have hi : Integrable g sample := integrable_score
    (chart_cont.comp continuous_snd).measurable
    ((rot_cont.comp continuous_fst).mul continuous_const).measurable
  have hj := hi.integral_prod_left
  apply hj.congr
  refine Filter.Eventually.of_forall fun t => ?_
  exact integral_prod (fun p : ℝ × ℝ => score (chart p.1 p.2) (rot t * (r : ℂ)))
    (integrable_score chart_cont.measurable measurable_const (μ := square))

lemma correction_mean (r : ℝ) : radialMean r = baseMass + circleCorrection r := by
  unfold circleCorrection
  simp_rw [cellCorrection_eq]
  rw [integral_sub (cellMean_integrable r) (integrable_const _)]
  simp [radialMean, integral_const, Measure.real]

theorem tiny_cell {v : ℂ} (hp : 0 < ‖v‖) (hv : ‖v‖ ≤ 1/8192) :
    cellCorrection v ≤ 12*(16/15500) := by
  have hI : Integrable (fun p : ℝ × ℝ => correction (chart p.1 p.2) v) square :=
    (integrable_score chart_cont.measurable measurable_const).sub
      (far_integrable chart_cont.measurable)
  have hb := bands_measurable v
  have hJ : Integrable (fun p => 12 * (bands v).indicator (1:ℝ × ℝ → ℝ) p) square :=
    ((integrable_const (μ := square) (1:ℝ)).indicator hb).const_mul 12
  have hbox : ∀ᵐ p ∂square, p ∈ Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1 := by
    unfold square uniform
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  unfold cellCorrection
  apply (integral_mono_ae hI hJ ?_).trans
  · rw [integral_const_mul, integral_indicator_one hb]
    linarith [bands_bound hp hv]
  filter_upwards [hbox] with p h
  unfold correction
  by_cases h' : far (chart p.1 p.2) < score (chart p.1 p.2) v
  · have hb' : p ∈ bands v := positive_in_bands h.1 h.2 hv h'
    rw [Set.indicator_of_mem hb', Pi.one_apply]
    have hf : 0 ≤ far (chart p.1 p.2) := by unfold far; split <;> norm_num
    linarith [(score_range (chart p.1 p.2) v).2]
  · have hn : 0 ≤ (bands v).indicator (1:ℝ × ℝ → ℝ) p :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    linarith

theorem tiny_circle {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/8192) :
    circleCorrection r ≤ 0.0129 := by
  have hi : Integrable (fun t => cellCorrection (rot t * (r:ℂ))) uniform := by
    simp_rw [cellCorrection_eq]
    exact (cellMean_integrable r).sub (integrable_const _)
  have hh (t : ℝ) : cellCorrection (rot t * (r:ℂ)) ≤ 12*(16/15500) := by
    have h : ‖rot t * (r:ℂ)‖ = r := by
      rw [norm_mul,rot_norm,Complex.norm_real,Real.norm_of_nonneg hr.le,one_mul]
    exact tiny_cell (by rwa [h]) (by rwa [h])
  apply (integral_mono hi (integrable_const _) hh).trans
  norm_num [integral_const, Measure.real]

def ceilingPair (r : ℝ) : ℝ := if critical r then 0.0193 else 0.0129

/-- The remaining radial inequality, restricted to the non-tiny annulus. -/
def AnnulusEstimate : Prop :=
  ∀ r : ℝ, 1/8192 ≤ r → r ≤ 48 → circleCorrection r ≤ ceilingPair r

theorem pair_of_annulus (h : AnnulusEstimate) : PairEstimate := by
  intro r hr hu
  have he : circleCorrection r ≤ ceilingPair r := by
    rcases le_total (1/8192) r with hm|hm
    · exact h r hm hu
    · exact (tiny_circle hr hm).trans (by unfold ceilingPair; split <;> norm_num)
  rw [correction_mean]
  unfold budget
  unfold ceilingPair at he
  split_ifs at he ⊢ <;> linarith [base_bound]

/-- A fully explicit conditional theorem. Its first input is the unresolved
radial inequality, never an axiom or the output of the external verifier. -/
theorem cover_of_annulus (h : AnnulusEstimate) (s : Finset ℂ) (hs : s.card ≤ 13) :
    Covered s := cover_of_pair_estimate (pair_of_annulus h) s hs

end Inaba13
