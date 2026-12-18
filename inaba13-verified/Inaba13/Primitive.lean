import Inaba13.Copies

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/-- Explicit antiderivative of the degree 58 geometric polynomial. -/
def approxG (t : ℝ) :=
  ∑ j ∈ range 30, (-1/3:ℝ)^j * (t^(2*j+1) / (((2*j:ℕ):ℝ) + 1))

def polyG (t : ℝ) := ∑ j ∈ range 30, (-1/3:ℝ)^j * t^(2*j)

lemma poly_cont : Continuous polyG := by unfold polyG; fun_prop

lemma g_cont : Continuous g := by
  unfold g
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

lemma poly_integral (a b : ℝ) : (∫ t in a..b, polyG t) = approxG b - approxG a := by
  have hi (j : ℕ) (_ : j ∈ range 30) :
      IntervalIntegrable (fun t => (-1/3:ℝ)^j * t^(2*j)) volume a b :=
    (show Continuous (fun t : ℝ => (-1/3:ℝ)^j * t^(2*j)) by fun_prop).intervalIntegrable a b
  unfold polyG approxG
  rw [intervalIntegral.integral_finset_sum hi,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  ring

lemma poly_error {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    |g t - polyG t| ≤ (1/3:ℝ)^30 := by
  let v := (-1/3:ℝ)*t^2
  have hp : (3:ℝ)+t^2 ≠ 0 := by positivity
  have h₁ : polyG t = ∑ j ∈ range 30, v^j := by
    unfold polyG v; simp_rw [mul_pow,pow_mul]
  have he : g t - polyG t = g t * v^30 := by
    have h₀ : g t * (v-1) = -1 := by
      unfold g v; field_simp; ring
    have hh := congrArg (fun r : ℝ => g t*r) (geom_sum_mul v 30)
    rw [← h₁] at hh
    linear_combination hh - polyG t * h₀
  have hv : |v| ≤ 1/3 := by
    rw [abs_le]
    unfold v; constructor <;> nlinarith [ht.1,ht.2]
  rw [he,abs_mul,abs_of_pos (g_pos t),abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (g_le t)).trans
    (pow_le_pow_left₀ (abs_nonneg _) hv _)

lemma g_integral {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(∫ t in a..b, g t) - (approxG b - approxG a)| ≤ (1/3:ℝ)^30*(b-a) := by
  rw [← poly_integral,← intervalIntegral.integral_sub
      (g_cont.intervalIntegrable _ _) (poly_cont.intervalIntegrable _ _),
    ← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le hab] at ht
  rw [Real.norm_eq_abs]
  exact poly_error ⟨ha.trans ht.1.le,ht.2.trans hb⟩

/-- A nonconstant affine denominator needs no transcendental estimates. -/
def affine (p q t : ℝ) := p+q*t

lemma affine_le {p q a b : ℝ} (ha : affine p q a ≤ 0) (hb : affine p q b ≤ 0)
    {t} (ht : t ∈ Set.Icc a b) : affine p q t ≤ 0 := by
  unfold affine at *
  rcases le_total 0 q with h|h
  · linarith [mul_le_mul_of_nonneg_left ht.2 h]
  · linarith [mul_le_mul_of_nonpos_left ht.1 h]

lemma affine_one {p q a b : ℝ} (ha : 1 ≤ affine p q a) (hb : 1 ≤ affine p q b)
    {t} (ht : t ∈ Set.Icc a b) : 1 ≤ affine p q t := by
  unfold affine at *
  rcases le_total 0 q with h|h
  · linarith [mul_le_mul_of_nonneg_left ht.1 h]
  · linarith [mul_le_mul_of_nonpos_left ht.2 h]

lemma recip_integrable {p q a b : ℝ} (hab : a ≤ b)
    (ha : 1 ≤ affine p q a) (hb : 1 ≤ affine p q b) :
    IntervalIntegrable (fun t => ((affine p q t)⁻¹)^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact (ContinuousOn.inv₀ (by unfold affine; fun_prop) (fun t ht =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (affine_one ha hb ht)))).pow _

lemma recip_area {p q a b : ℝ} (hab : a ≤ b)
    (ha : 1 ≤ affine p q a) (hb : 1 ≤ affine p q b) :
    (∫ t in a..b, ((affine p q t)⁻¹)^2) = (b-a)/(affine p q a * affine p q b) := by
  let F (t : ℝ) := (t-a)/(affine p q a * affine p q t)
  have ha' : affine p q a ≠ 0 := by linarith
  have hd (t) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt F (((affine p q t)⁻¹)^2) t := by
    rw [Set.uIcc_of_le hab] at ht
    have ht' : affine p q t ≠ 0 := by linarith [affine_one ha hb ht]
    have hm : HasDerivAt (affine p q) q t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul q).const_add p)
    convert ((hasDerivAt_id' t).sub_const a).div (hm.const_mul (affine p q a))
      (mul_ne_zero ha' ht') using 1
    field_simp
    unfold affine; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (recip_integrable hab ha hb)]
  simp [F]

def panel (p q d e f t : ℝ) := d + e*g t + f*((affine p q t)⁻¹)^2

/-- A rational expression for rational endpoints and coefficients. -/
def panelBound (p q d e f a b : ℝ) :=
  (b-a)*d + e*(approxG b - approxG a) + |e| *((1/3:ℝ)^30*(b-a)) +
    f*((b-a)/(affine p q a * affine p q b))

lemma slice_between (n c : ℂ) (δ : ℝ) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (slice n c δ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((slice_int n c δ).mono_set (Set.Icc_subset_Icc ha hb))

theorem panel_le {n c : ℂ} {δ a b p q d e f : ℝ}
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hl : 1 ≤ affine p q a) (hr : 1 ≤ affine p q b)
    (h : ∀ t ∈ Set.Icc a b, slice n c δ t ≤ panel p q d e f t) :
    (∫ t in a..b, slice n c δ t) ≤ panelBound p q d e f a b := by
  have hi := (g_cont.intervalIntegrable a b (μ := volume)).const_mul e
  have hj := (recip_integrable hab hl hr).const_mul f
  have hk : IntervalIntegrable (fun _ => d) volume a b := intervalIntegrable_const
  apply (intervalIntegral.integral_mono_on hab (slice_between n c δ ha hab hb)
    ((hk.add hi).add hj) h).trans
  unfold panelBound
  erw [intervalIntegral.integral_add (hk.add hi) hj,intervalIntegral.integral_add hk hi,
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul e g,
      intervalIntegral.integral_const_mul f,recip_area hab hl hr]
  have hm := mul_le_mul_of_nonneg_left (g_integral ha hab hb) (abs_nonneg e)
  rw [← abs_mul] at hm
  linarith only [(abs_le.mp hm).2]

end Inaba13.Area
