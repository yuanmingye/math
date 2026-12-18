import Inaba13.Table

/-! Geometric computation of the base term. At a fixed height a shear is
just a translation modulo one period. The resulting rectangle has two
mirror halves and a directly bounded vertical cross-section. -/
noncomputable section
namespace Inaba13
open MeasureTheory
open scoped Classical

def far (x : ℂ) : ℝ := if 79/75 < gap x ^ 2 then 1 else 0
def baseMass : ℝ := ∫ a, ∫ b, far (chart a b) ∂uniform ∂uniform
def rect (a b : ℝ) : ℂ := chart (a - b/2) b
def foldX (a : ℝ) : ℝ := min (2*a) (2-2*a)

private lemma rect_coord (a b : ℝ) : rect a b = (⟨2*a, Real.sqrt 3*b⟩ : ℂ) := by
  apply Complex.ext <;> simp [rect,chart]
  ring

lemma far_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℂ} (hf : Measurable f) : Integrable (fun x => far (f x)) μ := by
  have hm : Measurable fun x => far (f x) :=
    Measurable.ite (measurableSet_lt measurable_const ((gap_cont.measurable.comp hf).pow_const (2:ℕ)))
      measurable_const measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun a => by unfold far; split <;> simp

private lemma rect_cont : Continuous (Function.uncurry rect) :=
  chart_cont.comp (show Continuous (fun p : ℝ × ℝ => (p.1-p.2/2,p.2)) by fun_prop)

private lemma rect_integrable : Integrable (Function.uncurry (fun a b => far (rect a b)))
    (uniform.prod uniform) := far_integrable rect_cont.measurable

theorem base_rect : baseMass = ∫ a, ∫ b, far (rect a b) ∂uniform ∂uniform := by
  have h : Integrable (Function.uncurry (fun a b => far (chart a b))) (uniform.prod uniform) :=
    far_integrable chart_cont.measurable
  unfold baseMass
  rw [integral_integral_swap h,integral_integral_swap rect_integrable]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun b => ?_
  have hp : Function.Periodic (fun a => far (chart a b)) 1 := by
    intro a
    have hh : chart (a+1) b = chart a b + lat (1,0) := by simp [lat, ← chart_add]
    simp only [far, hh, gap_add]
  exact (unit_shift hp (-(b/2))).symm

private lemma rect_dist (a b : ℝ) (k : ℤ × ℤ) :
    ‖rect a b-lat k‖ ^ 2 = (2*a-(2*(k.1:ℝ)+k.2))^2+3*(b-k.2)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,rect_coord]
  simp only [lat,chart,Complex.sub_re,Complex.sub_im]
  nlinarith only [congrArg (fun x : ℝ => x*(b-k.2)^2)
    (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

lemma section_bound {a b : ℝ} (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (h : 79/75 < gap (rect a b)^2) :
    b ∈ Set.Ioc (cap (foldX a)) (1-cap (1-foldX a)) := by
  have hl (k : ℤ × ℤ) : 79/75 < (2*a-(2*(k.1:ℝ)+k.2))^2+3*(b-k.2)^2 := by
    rw [← rect_dist]
    exact h.trans_le (pow_le_pow_left₀ (Metric.infDist_nonneg) (gap_le _ _) _)
  have h0 := hl (0,0)
  have h1 := hl (1,0)
  have h2 := hl (0,1)
  norm_num at h0 h1 h2
  constructor
  · apply (Real.sqrt_lt' hb.1).mpr
    unfold foldX
    rcases le_total (2*a) (2-2*a) with hh|hh
    · rw [min_eq_left hh]; nlinarith
    · rw [min_eq_right hh]; nlinarith
  · rw [le_sub_comm]
    apply Real.sqrt_le_iff.mpr
    refine ⟨sub_nonneg.mpr hb.2,?_⟩
    unfold foldX
    rcases le_total (2*a) (2-2*a) with hh|hh
    · rw [min_eq_left hh]; nlinarith
    · rw [min_eq_right hh]; nlinarith

lemma vertical_estimate (a : ℝ) :
    (∫ b, far (rect a b) ∂uniform) ≤ width (foldX a) := by
  let J := Set.Ioc (cap (foldX a)) (1-cap (1-foldX a))
  have hj : MeasurableSet J := measurableSet_Ioc
  have hc : Measurable (rect a) := (rect_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hi : Integrable (fun b => far (rect a b)) uniform := far_integrable hc
  have hu : Integrable (J.indicator (1 : ℝ → ℝ)) uniform :=
    (integrable_const (μ := uniform) (1:ℝ)).indicator hj
  have h : (∫ b, far (rect a b) ∂uniform) ≤ ∫ b, J.indicator (1:ℝ → ℝ) b ∂uniform := by
    apply integral_mono_ae hi hu
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc (0:ℝ) 1) measurableSet_Ioc] with b hb
    unfold far
    split
    · next he => rw [Set.indicator_of_mem (show b ∈ J from section_bound hb he)]; exact le_rfl
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [integral_indicator_one hj] at h
  refine h.trans ?_
  calc
    uniform.real J ≤ volume.real J := by
      unfold uniform Measure.real
      rw [Measure.restrict_apply hj]
      exact measureReal_mono Set.inter_subset_left (by simp [J, Real.volume_Ioc])
    _ = _ := by unfold J width; rw [Real.volume_real_Ioc, sub_right_comm]

private lemma folded_width :
    (∫ a, width (foldX a) ∂uniform) = ∫ x in (0:ℝ)..1, width x := by
  have hc : Continuous (fun a => width (foldX a)) := width_cont.comp
    (show Continuous foldX by unfold foldX; fun_prop)
  unfold uniform
  rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1)]
  have h1 : (∫ a in (0:ℝ)..(1/2:ℝ), width (foldX a)) =
      ∫ a in (0:ℝ)..(1/2:ℝ), width (2*a) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num)]
    intro a ha
    simp only [foldX,min_eq_left (show 2*a ≤ 2-2*a by linarith [ha.2])]
  have h2 : (∫ a in (1/2:ℝ)..1, width (foldX a)) =
      ∫ a in (1/2:ℝ)..1, width (2*(1-a)) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num)]
    intro a ha
    simp only [foldX,min_eq_right (show 2-2*a ≤ 2*a by linarith [ha.1]),mul_sub,mul_one]
  rw [h1,h2,intervalIntegral.integral_comp_sub_left (fun a => width (2*a)) 1]
  norm_num [intervalIntegral.integral_comp_mul_left width (show (2:ℝ) ≠ 0 by norm_num)]
  ring

theorem base_width : baseMass ≤ ∫ x in (0:ℝ)..1, width x := by
  have hc : Continuous (fun a => width (foldX a)) := width_cont.comp
    (show Continuous foldX by unfold foldX; fun_prop)
  have hu : Integrable (fun a => width (foldX a)) uniform :=
    hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [base_rect]
  exact (integral_mono rect_integrable.integral_prod_left hu vertical_estimate).trans
    folded_width.le

theorem base_bound : baseMass ≤ 0.0589 := base_width.trans width_integral_bound

end Inaba13
