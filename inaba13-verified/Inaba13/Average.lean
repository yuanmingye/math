import Inaba13.Score
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Actual Lebesgue probability, not an axiomatized expectation operator.
All three coordinates are uniform on (0,1]. The first measures full turns
and the last two are coordinates of a fundamental parallelogram. -/
noncomputable section
namespace Inaba13
open MeasureTheory
open scoped Classical

abbrev Ω := ℝ × ℝ × ℝ
def uniform : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioc]

def sample : Measure Ω := uniform.prod (uniform.prod uniform)
instance : IsProbabilityMeasure sample := by unfold sample; infer_instance

def rot (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t : ℝ):ℂ)*Complex.I)
lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma rot_add (t s : ℝ) : rot (t+s) = rot t * rot s := by
  unfold rot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rot_period (t : ℝ) : rot (t+1) = rot t := by
  have he : rot 1 = 1 := by simp [rot]
  rw [rot_add, he, mul_one]

lemma rot_phase (v : ℂ) (t : ℝ) :
    rot (t + v.arg / (2*Real.pi)) * (‖v‖ : ℂ) = rot t * v := by
  have hh : 2 * Real.pi ≠ 0 := by positivity
  rw [rot_add, mul_assoc]
  congr 1
  unfold rot
  rw [mul_div_cancel₀ _ hh, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I v

def place (u : Ω) (x : ℂ) := rot u.1 * x + chart u.2.1 u.2.2
def pair (x y : ℂ) (u : Ω) := score (place u x) (place u y - place u x)

lemma measurable_score {α : Type*} [MeasurableSpace α] {x v : α → ℂ}
    (hx : Measurable x) (hv : Measurable v) : Measurable fun a => score (x a) (v a) := by
  have hg := gap_cont.measurable.comp hx
  have hm : MeasurableSet {a | blocked (x a) (v a)} := by
    unfold blocked
    rw [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro k
    have hsub := hx.sub (measurable_const (a := lat k))
    have he := hsub.div (Complex.measurable_ofReal.comp hsub.norm)
    exact (measurableSet_eq_fun hg hsub.norm).inter
      (measurableSet_le measurable_const (gap_cont.measurable.comp (he.add hv)))
  exact Measurable.ite (measurableSet_le (gap_cont.measurable.comp (hx.add hv)) hg)
    (Measurable.ite (measurableSet_lt measurable_const (hg.pow_const (2:ℕ)))
      measurable_const
      (Measurable.ite ((measurableSet_le measurable_const hg).inter hm)
        measurable_const measurable_const)) measurable_const

lemma chart_eq (a b : ℝ) :
    chart a b = ((2*a+b:ℝ):ℂ) + ((Real.sqrt 3*b:ℝ):ℂ)*Complex.I := by
  exact (Complex.re_add_im (chart a b)).symm

lemma chart_cont : Continuous (fun y : ℝ × ℝ => chart y.1 y.2) := by
  simp only [chart_eq]
  fun_prop

lemma rot_cont : Continuous rot := by
  unfold rot
  fun_prop

lemma place_cont (x : ℂ) : Continuous (fun u => place u x) :=
  ((rot_cont.comp continuous_fst).mul continuous_const).add (chart_cont.comp continuous_snd)

lemma integrable_score {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {x v : α → ℂ} (hx : Measurable x) (hv : Measurable v) :
    Integrable (fun a => score (x a) (v a)) μ := by
  apply Integrable.of_bound (measurable_score hx hv).aestronglyMeasurable 12
  apply Filter.Eventually.of_forall
  intro a
  obtain ⟨hl,hu⟩ := score_range (x a) (v a)
  rwa [Real.norm_eq_abs, abs_of_nonneg hl]

lemma integrable_pair (x y : ℂ) : Integrable (pair x y) sample :=
  integrable_score (place_cont x).measurable
    ((place_cont y).measurable.sub (place_cont x).measurable)

lemma unit_shift {f : ℝ → ℝ} (h : Function.Periodic f 1) (a : ℝ) :
    (∫ t, f (t+a) ∂uniform) = ∫ t, f t ∂uniform := by
  unfold uniform
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm 1 a] using h.intervalIntegral_add_eq a 0

def cellMean (v : ℂ) : ℝ :=
  ∫ a, ∫ b, score (chart a b) v ∂uniform ∂uniform

lemma cell_shift (c v : ℂ) :
    (∫ a, ∫ b, score (c + chart a b) v ∂uniform ∂uniform) = cellMean v := by
  obtain ⟨r,s,rfl⟩ := chart_surj c
  let f (a : ℝ) := ∫ b, score (chart a b) v ∂uniform
  have he (a b : ℝ) : score (chart (a+1) b) v = score (chart a b) v := by
    have h : chart (a+1) b = chart a b + lat (1,0) := by
      simp [lat, ← chart_add]
    rw [h, score_add]
  have hf : Function.Periodic f 1 := by
    intro a
    unfold f
    simp only [he]
  unfold cellMean
  refine Eq.trans ?_ (unit_shift hf r)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun a => ?_
  have hp : Function.Periodic (fun b => score (chart (a+r) b) v) 1 := by
    intro b
    have h : chart (a+r) (b+1) = chart (a+r) b + lat (0,1) := by
      simp [lat, ← chart_add]
    simp only [h,score_add]
  simp_rw [← chart_add, add_comm r a, add_comm s]
  exact unit_shift hp s

/-- The single explicit radial function whose upper bound is needed. -/
def radialMean (r : ℝ) : ℝ := ∫ t, cellMean (rot t * (r:ℂ)) ∂uniform

theorem pair_mean (x y : ℂ) :
    (∫ u, pair x y u ∂sample) = radialMean (dist x y) := by
  unfold sample
  rw [integral_prod _ (integrable_pair x y)]
  rw [dist_comm,dist_eq_norm]
  let v := y-x
  have hp : Function.Periodic (fun t => cellMean (rot t * (‖v‖:ℂ))) 1 := by
    intro t
    simp only [rot_period]
  refine Eq.trans ?_ (unit_shift hp (v.arg / (2*Real.pi)))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have hi : Integrable (fun b : ℝ × ℝ => pair x y (t,b)) (uniform.prod uniform) := by
    have hm (c : ℂ) : Measurable (fun b : ℝ × ℝ => place (t,b) c) :=
      (place_cont c).measurable.comp (measurable_const.prodMk measurable_id)
    exact integrable_score (hm x) ((hm y).sub (hm x))
  dsimp only
  rw [integral_prod _ hi]
  simp only [rot_phase, pair, place, add_sub_add_right_eq_sub, ← mul_sub]
  exact cell_shift _ _

end Inaba13
