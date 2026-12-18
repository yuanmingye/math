import Inaba13.Deep
import Inaba13.StrideGeometry

/-! Six angle windows of total relative length 1/12. On each, the
displacement of a critical pair is within 0.095 of a lattice vector. -/
noncomputable section
namespace Inaba13.Deep
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 430000

def align (v : ℂ) (t : ℝ) : ℝ :=
  if gap (rot t*v) ≤ 0.095 then 0.0116 else 0

lemma align_int (v : ℂ) {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (align v) μ := by
  have h : MeasurableSet {t | gap (rot t*v) ≤ 0.095} :=
    measurableSet_le (gap_cont.comp (rot_cont.mul continuous_const)).measurable measurable_const
  exact (integrable_const (μ := μ) (0.0116:ℝ)).indicator h

lemma align_period (v : ℂ) : Function.Periodic (align v) (1/6) := by
  intro t
  have eq : gap (rot (t+1/6)*v) = gap (rot t*v) := by
    rw [add_comm t,rot_add,mul_assoc]
    exact sixth.gap_eq _
  simp only [align,eq]

lemma align_near {r : ℝ} (hr : critical r) {t : ℝ}
    (ht : t ∈ Set.Icc (-(1/144)) (1/144)) : align (r:ℂ) t = 0.0116 := by
  rcases hr with ⟨hl,hu⟩
  have hp : 0 ≤ r := by linarith
  have ha : |2*Real.pi*(t-0)| ≤ 0.044 := by
    rw [sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    have he : |t| ≤ 1/144 := abs_le.mpr ht
    nlinarith only [Real.pi_lt_d20,mul_le_mul_of_nonneg_left he Real.pi_pos.le]
  have hb : (r-2)^2 ≤ (1/32:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hd := Stride.Block.chord r 2 t 0 hp (by norm_num)
  have hg : rot 0*((2:ℝ):ℂ) = lat (1,0) := by
    apply Complex.ext <;> norm_num [rot,lat,chart]
  rw [hg] at hd
  have he : (2*Real.pi*(t-0))^2 ≤ (0.044:ℝ)^2 := by
    rw [← sq_abs]
    gcongr
  have hb' := mul_le_mul (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2)) he
    (sq_nonneg _) (by norm_num)
  unfold align
  refine if_pos ((gap_le _ (1,0)).trans ?_)
  nlinarith only [hd,hb,hb']

lemma one_sixth {r : ℝ} (hr : critical r) (a : ℝ) :
    0.0116/72 ≤ ∫ t in a..a+1/6, align (r:ℂ) t := by
  let f := align (r:ℂ)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff,Set.uIoc]
    exact align_int _
  have hk : ∀ t, 0 ≤ f t := fun t => by unfold f align; split <;> norm_num
  rw [(align_period _).intervalIntegral_add_eq a (-(1/144))]
  have hm := intervalIntegral.integral_mono_interval (f := f)
    (le_refl (-(1/144:ℝ))) (by norm_num : -(1/144:ℝ) ≤ 1/144)
    (by norm_num : (1/144:ℝ) ≤ -(1/144)+1/6)
    (Filter.Eventually.of_forall hk) (hi _ _)
  refine le_trans ?_ hm
  rw [intervalIntegral.integral_congr (g := fun _ => 0.0116) (by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : -(1/144:ℝ) ≤ 1/144)] at ht
    exact align_near hr ht),intervalIntegral.integral_const]
  norm_num

lemma aligned {r : ℝ} (hr : critical r) :
    0.0116/12 ≤ ∫ t, align (r:ℂ) t ∂uniform := by
  let a : ℕ → ℝ := fun j => j/6
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := align (r:ℂ)) (n := 6) (a := a) (fun _ _ => by
      rw [intervalIntegrable_iff,Set.uIoc]
      exact align_int _)
  rw [show a 0 = 0 by simp [a], show a 6 = 1 by norm_num [a]] at hs
  unfold uniform
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← hs]
  have bound (k : ℕ) (_ : k ∈ range 6) :
      0.0116/72 ≤ ∫ t in a k..a (k+1), align (r:ℂ) t := by
    rw [show a (k+1) = a k+1/6 by unfold a; push_cast; ring]
    exact one_sixth hr _
  refine le_trans ?_ (sum_le_sum bound)
  norm_num

theorem both (x y : ℂ) (h : critical (dist x y)) :
    0.0116/12 ≤ ∫ u, dark (place u x) (place u y) ∂sample := by
  let v := y-x
  have hv : critical ‖v‖ := by rwa [dist_comm,dist_eq_norm] at h
  have hp : Function.Periodic (align (‖v‖:ℂ)) 1 := fun t => by simp only [align,rot_period]
  have ha := aligned hv
  rw [← unit_shift hp (v.arg / (2*Real.pi))] at ha
  have hj := dark_int (μ := sample) (place_cont x).measurable (place_cont y).measurable
  unfold sample at hj ⊢
  rw [integral_prod _ hj]
  refine ha.trans (integral_mono ?_ hj.integral_prod_left ?_)
  · simpa only [align,rot_phase] using (align_int (μ := uniform) v)
  intro t
  change align (‖v‖:ℂ) (t + v.arg / (2*Real.pi)) ≤
    ∫ u : ℝ × ℝ, dark (rot t*x + chart u.1 u.2) (rot t*y + chart u.1 u.2) ∂square
  unfold align
  rw [rot_phase]
  split
  · next he =>
    have hr : gap (rot t*y-rot t*x) ≤ 0.095 := by rwa [← mul_sub]
    exact at_angle (rot t*x) (rot t*y) hr
  · apply integral_nonneg
    intro
    simp only [dark,Pi.zero_apply]
    split <;> norm_num

end Inaba13.Deep
