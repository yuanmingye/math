import Inaba13.Average

/-! A kernel-checkable upper bound on the area outside the enlarged disks.
The width of a vertical section is convex. On each subinterval the integral
is at most its trapezoidal sum, proved by reflecting about the midpoint. -/
noncomputable section
namespace Inaba13
open MeasureTheory

def cap (x : ℝ) := Real.sqrt ((79/75 - x^2)/3)
def width (x : ℝ) := max (1 - cap x - cap (1-x)) 0

lemma width_cont : Continuous width := by
  unfold width cap
  fun_prop

lemma width_symm (x : ℝ) : width (1-x) = width x := by
  unfold width
  rw [sub_sub_cancel, sub_right_comm]

private lemma sq_chord (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  nlinarith only [h, congrArg (fun u => u*(a*x^2+b*y^2)) hab]

lemma cap_concave (x y a b : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*cap x + b*cap y ≤ cap (a*x+b*y) := by
  have hs (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : (cap z)^2 = (79/75-z^2)/3 := by
    exact Real.sq_sqrt (by nlinarith [hz.1,hz.2])
  apply Real.le_sqrt_of_sq_le
  apply le_trans (sq_chord (cap x) (cap y) a b ha hb hab)
  rw [hs x hx, hs y hy]
  linarith only [hab,sq_chord x y a b ha hb hab]

lemma width_convex (x y a b : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    width (a*x+b*y) ≤ a*width x + b*width y := by
  have h1 := cap_concave x y a b hx hy ha hb hab
  have h2 := cap_concave (1-x) (1-y) a b
    ⟨by linarith [hx.2],by linarith [hx.1]⟩ ⟨by linarith [hy.2],by linarith [hy.1]⟩ ha hb hab
  rw [show a*(1-x)+b*(1-y) = 1-(a*x+b*y) by linarith] at h2
  unfold width
  apply max_le
  · have hm (z : ℝ) := le_max_left (1-cap z-cap (1-z)) 0
    linarith only [hab,h1,h2,mul_le_mul_of_nonneg_left (hm x) ha,
      mul_le_mul_of_nonneg_left (hm y) hb]
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

lemma trapezoid (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
    (∫ t in x..y, width t) ≤ (y-x)*(width x+width y)/2 := by
  have point (t : ℝ) (ht : t ∈ Set.Icc x y) : width t + width (x+y-t) ≤ width x + width y := by
    let a := (y-t)/(y-x)
    let b := (t-x)/(y-x)
    have hd : 0 < y-x := sub_pos.mpr hxy
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.2) hd.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht.1) hd.le
    have hab : a+b=1 := by unfold a b; field_simp; ring
    have hh (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : c+d=1) :=
      width_convex x y c d ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans hxy.le,hy⟩ hc hd he
    have h1 := hh a b ha hb hab
    have h2 := hh b a hb ha (by linarith)
    rw [show a*x+b*y = t by unfold a b; field_simp; ring] at h1
    rw [show b*x+a*y = x+y-t by unfold a b; field_simp; ring] at h2
    nlinarith only [h1,h2,congrArg (fun c => c*(width x + width y)) hab]
  have hi := width_cont.intervalIntegrable (μ := volume) x y
  have hj := (width_cont.comp (continuous_const.sub continuous_id : Continuous
    (fun t : ℝ => x+y-t))).intervalIntegrable (μ := volume) x y
  change IntervalIntegrable (fun t => width (x+y-t)) volume x y at hj
  have hh := intervalIntegral.integral_mono_on hxy.le (hi.add hj)
    (intervalIntegrable_const (c := width x + width y)) point
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_comp_sub_left,
    add_sub_cancel_right, add_sub_cancel_left] at hh
  linarith

end Inaba13
