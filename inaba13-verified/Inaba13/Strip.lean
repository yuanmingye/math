import Inaba13.Base

/-! A strip bound on the fundamental cell. One of the two oblique-coordinate
slopes has magnitude at least twice the length of the displacement. -/
noncomputable section
namespace Inaba13
open MeasureTheory

abbrev square := uniform.prod uniform

private lemma along_axis {m T : ℝ} (c : ℝ) (hm : 0 < |m|) (hT : T ≤ |m|/15500)
    {S : Set ℝ} (hs : ∀ a ∈ S, m*a+c ∈ Set.Icc 0 T) :
    uniform.real S ≤ 1/15500 := by
  let z := -c/m
  have hn : m ≠ 0 := abs_pos.mp hm
  have bound (u : ℝ) (h : S ⊆ Set.Icc u (u+1/15500)) : uniform.real S ≤ 1/15500 := by
    apply (measureReal_mono (μ := uniform) h).trans
    unfold uniform Measure.real
    rw [Measure.restrict_apply measurableSet_Icc]
    refine (measureReal_mono (μ := volume) Set.inter_subset_left
      (s₂ := Set.Icc u (u+1/15500)) (by simp [Real.volume_Icc])).trans ?_
    rw [Real.volume_real_Icc,add_sub_cancel_left]
    norm_num
  have hz : m*z = -c := mul_div_cancel₀ _ hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · apply bound (z - 1/15500)
    rw [abs_of_neg hl] at hT
    intro a ha
    obtain ⟨h1,h2⟩ := hs a ha
    exact ⟨(mul_le_mul_iff_of_pos_left (neg_pos.mpr hl)).mp (by linarith),
      (mul_le_mul_iff_of_pos_left (neg_pos.mpr hl)).mp (by linarith)⟩
  · apply bound z
    rw [abs_of_pos hl] at hT
    intro a ha
    obtain ⟨h1,h2⟩ := hs a ha
    exact ⟨(mul_le_mul_iff_of_pos_left hl).mp (by linarith),
      (mul_le_mul_iff_of_pos_left hl).mp (by linarith)⟩

private lemma integrate_slices {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (h : (∀ a, uniform.real {b | (a,b) ∈ S} ≤ 1/15500) ∨
         (∀ b, uniform.real {a | (a,b) ∈ S} ≤ 1/15500)) :
    square.real S ≤ 1/15500 := by
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) square :=
    (integrable_const (μ := square) (1:ℝ)).indicator hS
  rw [← integral_indicator_one hS]
  have hconst : (∫ _ : ℝ, (1:ℝ)/15500 ∂uniform) = 1/15500 := by
    simp [integral_const,Measure.real]
  rw [← hconst]
  rcases h with h|h
  · rw [integral_prod _ hi]
    apply integral_mono hi.integral_prod_left (integrable_const _)
    intro a
    have hm : MeasurableSet {b | (a,b) ∈ S} :=
      (measurable_const.prodMk measurable_id) hS
    change (∫ b, ({b | (a,b) ∈ S} : Set ℝ).indicator 1 b ∂uniform) ≤ 1/15500
    rw [integral_indicator_one hm]
    exact h a
  · rw [integral_prod_symm _ hi]
    apply integral_mono hi.integral_prod_right (integrable_const _)
    intro b
    have hm : MeasurableSet {a | (a,b) ∈ S} :=
      (measurable_id.prodMk measurable_const) hS
    change (∫ a, ({a | (a,b) ∈ S} : Set ℝ).indicator 1 a ∂uniform) ≤ 1/15500
    rw [integral_indicator_one hm]
    exact h b

def diffSq (x w : ℂ) := ‖x‖^2 - ‖x+w‖^2
def strip (z w : ℂ) : Set (ℝ × ℝ) :=
  {p | diffSq (chart p.1 p.2 - z) w ∈ Set.Icc 0 (2*‖w‖/15500)}

lemma strip_measurable (z w : ℂ) : MeasurableSet (strip z w) := by
  have hc : Continuous fun p : ℝ × ℝ => diffSq (chart p.1 p.2 - z) w := by
    unfold diffSq
    exact ((chart_cont.sub continuous_const).norm.pow 2).sub
      (((chart_cont.sub continuous_const).add continuous_const).norm.pow 2)
  exact hc.measurable measurableSet_Icc

private def U (w : ℂ) := -4*w.re
private def V (w : ℂ) := -2*(w.re+Real.sqrt 3*w.im)

private lemma slope (w : ℂ) : 2*‖w‖ ≤ |U w| ∨ 2*‖w‖ ≤ |V w| := by
  have he : U w ^ 2 - U w*V w + V w^2 = 12*‖w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    unfold U V
    nlinarith only [congrArg (fun a => a*w.im^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  by_contra! h
  have hs {a b : ℝ} (h : |a| < b) : a^2 < b^2 := by
    nlinarith [sq_abs a,abs_nonneg a]
  nlinarith [hs h.1,hs h.2,sq_nonneg (U w + V w)]

private lemma linear_diff (a b : ℝ) (z w : ℂ) :
    diffSq (chart a b-z) w = U w*a + V w*b + diffSq (-z) w := by
  simp only [diffSq,U,V,chart,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re,Complex.add_im]
  ring

lemma strip_area (z w : ℂ) (hw : 0 < ‖w‖) : square.real (strip z w) ≤ 1/15500 := by
  apply integrate_slices (strip_measurable z w)
  rcases slope w with h|h
  · right
    intro b
    apply along_axis (m := U w) (T := 2*‖w‖/15500) (V w*b+diffSq (-z) w)
      (by linarith) (by linarith)
    intro a ha
    rw [← add_assoc,← linear_diff]
    exact ha
  · left
    intro a
    apply along_axis (m := V w) (T := 2*‖w‖/15500) (U w*a+diffSq (-z) w)
      (by linarith) (by linarith)
    intro b hb
    rw [← add_assoc, add_comm (V w*b),← linear_diff]
    exact hb

end Inaba13
