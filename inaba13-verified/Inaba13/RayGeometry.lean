import Inaba13.Slices

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

def g (t : ℝ) := 3/(3+t^2)
def cap (t : ℝ) := min 1 (79/75 * g t)
def point (n : ℂ) (t x : ℝ) := xy n (x,x/Real.sqrt 3*t)
def unitPoint (n : ℂ) (t : ℝ) := radial (point n t 1)

lemma g_pos (t) : 0 < g t := by unfold g; positivity

lemma g_le (t) : g t ≤ 1 := by
  unfold g; rw [div_le_iff₀ (by positivity)]; nlinarith

lemma g_min {t} (ht : t ∈ Set.Icc (-1:ℝ) 1) : 3/4 ≤ g t := by
  unfold g; rw [le_div_iff₀ (by positivity)]; nlinarith [ht.1,ht.2]

lemma g_cap (t) : g t ≤ cap t :=
  le_min (g_le _) (by linarith [g_pos t])

lemma point_sq {n : ℂ} (hn : ‖n‖ = 1) (t x : ℝ) :
    ‖point n t x‖^2 * g t = x^2 := by
  unfold point xy g
  rw [norm_mul,hn,one_mul,ns]
  dsimp
  field_simp
  linear_combination -(x^2*t^2)*rt

lemma point_rad {n : ℂ} (t : ℝ) {x : ℝ} (hx : 0 < x) :
    radial (point n t x) = unitPoint n t := by
  have he : point n t x = (x:ℂ)*point n t 1 := by
    unfold point xy
    rw [mul_left_comm (x:ℂ)]
    congr 1
    apply Complex.ext <;> simp; ring
  unfold unitPoint radial
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.le,Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

lemma axis_angle {n m : ℂ} (hn : Axis n) (hm : Axis m) (hne : m ≠ n) :
    U m n ≤ 1/2 := by
  obtain ⟨a,ha⟩ := ax_lat hm
  obtain ⟨b,hb⟩ := ax_lat hn
  have hab : a ≠ b := by
    intro he; subst b
    exact hne (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (ha.symm.trans hb))
  have hd := lat_separated hab
  rw [dist_eq_norm,ha,hb,← mul_sub,norm_mul,Complex.norm_ofNat] at hd
  have he : ‖m-n‖^2 = ‖m‖^2+‖n‖^2-2*U m n := by
    rw [ns,ns,ns]; simp [U]; ring
  rw [hn.unit,hm.unit] at he
  nlinarith

lemma point_u {n m : ℂ} (hn : Axis n) (hm : Axis m) {t x : ℝ}
    (ht : t ∈ Set.Icc (-1:ℝ) 1) (hx : 0 ≤ x) : U m (point n t x) ≤ x := by
  have he : U m (point n t x) = x * (U m n - V m n * t/Real.sqrt 3) := by
    simp [point,xy,U,V]; ring
  rw [he]
  apply mul_le_of_le_one_right hx
  by_cases h : m = n
  · subst m
    have hs := ns n
    rw [hn.unit] at hs
    rw [show V n n = 0 by simp [V]; ring,zero_mul,zero_div,sub_zero]
    unfold U; nlinarith
  have ha := axis_angle hn hm h
  have hv := uv hm.unit n
  rw [hn.unit] at hv
  have hs : (V m n*t)^2 ≤ (V m n)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [ht.1,ht.2])
  have hp : 0 ≤ (1-U m n)*Real.sqrt 3 :=
    mul_nonneg (by linarith) (by positivity)
  suffices U m n - 1 ≤ V m n * t / Real.sqrt 3 by linarith
  rw [le_div_iff₀ (by positivity)]
  have hsq : ((1-U m n)*Real.sqrt 3)^2 ≥ (V m n*t)^2 := by
    rw [mul_pow,rt]
    nlinarith [mul_nonneg (show 0 ≤ 1-U m n by linarith) (show 0 ≤ 1-2*U m n by linarith)]
  nlinarith only [hp,hsq]

lemma point_cell {n} (hn : Axis n) {t x : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    gap (point n t x) = ‖point n t x‖ ∧
    ∀ k, gap (point n t x) = ‖point n t x - lat k‖ → k = 0 := by
  let z := point n t x
  have hz : ‖z‖ < 1.2 := by
    have hsq : ‖z‖^2*g t = x^2 := point_sq hn.unit t x
    nlinarith [mul_le_mul_of_nonneg_left (g_min ht) (sq_nonneg ‖z‖),hx.1,hx.2]
  have hu (m) (hm : Axis m) : U m z < 1 :=
    lt_of_le_of_lt (point_u hn hm ht hx.1.le) hx.2
  have h₀ : gap z ≤ ‖z‖ := by simpa using gap_le z 0
  have h₁ (k) (hk : gap z = ‖z-lat k‖) : k = 0 := by
    by_contra h
    exact (strict_cell hz hu h).not_ge (hk ▸ h₀)
  obtain ⟨k,hk⟩ := nearest z
  refine ⟨?_,h₁⟩
  rw [h₁ k hk,lat_zero,sub_zero] at hk
  exact hk

end Inaba13.Area
