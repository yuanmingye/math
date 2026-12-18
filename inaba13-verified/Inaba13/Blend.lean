import Inaba13.Scaling
import Inaba13.Panels

/-! Interpolation tests for a linear expression divided by √(3 + t²).
For the lower comparison two endpoint tests suffice. For the upper one
a mixed term certifies the sign on the entire interval. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Area
set_option maxHeartbeats 1200000

variable {u v a b k h p q t : ℝ}

lemma cross_term (hk : 0 ≤ k) (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : h*(3+a^2) ≤ k*u^2) (hb : h*(3+b^2) ≤ k*v^2) :
    h*(3+a*b) ≤ k*u*v := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ h*(3+a^2)*(h*(3+b^2)) := by
      linear_combination 3 * h^2 * sq_nonneg (a-b)
    _ ≤ k*u^2*(k*v^2) := mul_le_mul ha hb (by positivity) (by positivity)
    _ = _ := by ring

lemma interpolation (ha : h*(3+a^2) ≤ k*(affine p q a)^2)
    (hb : h*(3+b^2) ≤ k*(affine p q b)^2)
    (hm : h*(3+a*b) ≤ k*affine p q a*affine p q b)
    (ht : t ∈ Set.Icc a b) :
    h*(3+t^2) ≤ k*(affine p q t)^2 := by
  by_cases h₀ : a = b
  · rwa [show t = a by linarith [ht.1,ht.2]]
  have hp : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ht.1.trans ht.2) h₀)
  have hl := sub_nonneg.mpr ht.1
  have hr := sub_nonneg.mpr ht.2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold affine at *
  linear_combination (b-t)^2*ha + (t-a)^2*hb + 2*(b-t)*(t-a)*hm

lemma over (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hu : 0 ≤ affine p q a) (hv : 0 ≤ affine p q b)
    (ha : h*(3+a^2) ≤ k*(affine p q a)^2)
    (hb : h*(3+b^2) ≤ k*(affine p q b)^2)
    (ht : t ∈ Set.Icc a b) : h*(3+t^2) ≤ k*(affine p q t)^2 :=
  interpolation ha hb (cross_term hk hh hu hv ha hb) ht

lemma under (ha : k*(affine p q a)^2 ≤ h*(3+a^2))
    (hb : k*(affine p q b)^2 ≤ h*(3+b^2))
    (hm : k*affine p q a*affine p q b ≤ h*(3+a*b))
    (ht : t ∈ Set.Icc a b) :
    k*(affine p q t)^2 ≤ h*(3+t^2) := by
  have h' := interpolation (k := -k) (h := -h) (p := p) (q := q)
    (by linarith only [ha]) (by linarith only [hb]) (by linarith only [hm]) ht
  linarith only [h']

lemma endpoints (hab : a < b) (x y : ℝ) :
    ∃ p q : ℝ, affine p q a = x ∧ affine p q b = y := by
  let q := (y-x)/(b-a)
  refine ⟨x-q*a,q,?_,?_⟩
  · unfold affine; ring
  · have hh : q*(b-a) = y-x := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    unfold affine; linarith

variable {x y m n : ℕ}

lemma test_real (hx : x ≤ T) (hy : y ≤ T) :
    ((lhs m n:ℝ)-(rhs x y:ℝ)) =
      ((S:ℝ)^2*P^2)*(79*sc m*sc n-25*(3+val x*val y)) := by
  have hs := sPos
  simp only [lhs,rhs,Nat.mul_eq,Nat.cast_mul,cross_eq hx hy,sc]
  push_cast
  field_simp

lemma high_ok (hx : x ≤ T) (hy : y ≤ T)
    (ha : 1 ≤ affine p q (val x)) (hb : 1 ≤ affine p q (val y))
    (ea : affine p q (val x) = sc m) (eb : affine p q (val y) = sc n)
    (hf : high x y m n = true) (ht : t ∈ Set.Icc (val x) (val y)) :
    (affine p q t)⁻¹^2 ≤ 79/75 * g t := by
  have hi {x m : ℕ} (hh : x ≤ T) (h : rhs x x ≤ lhs m m) :
      25*(3+val x^2) ≤ 79*(sc m)^2 := by
    have he : (0:ℝ) ≤ (lhs m m:ℝ)-rhs x x := sub_nonneg.mpr (by exact_mod_cast h)
    rw [test_real hh hh] at he
    have hs := nonneg_of_mul_nonneg_right he (mul_pos (sq_pos_of_pos sPos) (sq_pos_of_pos pPos))
    linarith
  simp only [high,Bool.and_eq_true,Nat.ble_eq] at hf
  have h := over (k := 79) (h := 25) (by norm_num) (by norm_num)
    (zero_le_one.trans ha) (zero_le_one.trans hb)
    (by rw [ea]; exact hi hx hf.1) (by rw [eb]; exact hi hy hf.2) ht
  have hp := lt_of_lt_of_le zero_lt_one (affine_one ha hb ht)
  unfold g
  field_simp
  linarith only [h]

lemma low_ok (hx : x ≤ T) (hy : y ≤ T)
    (ha : 1 ≤ affine p q (val x)) (hb : 1 ≤ affine p q (val y))
    (ea : affine p q (val x) = sc m) (eb : affine p q (val y) = sc n)
    (hf : low x y m n = true) (ht : t ∈ Set.Icc (val x) (val y)) :
    79/75 * g t ≤ (affine p q t)⁻¹^2 := by
  have hi {x y m n : ℕ} (hx : x ≤ T) (hy : y ≤ T) (h : lhs m n ≤ rhs x y) :
      79*sc m*sc n ≤ 25*(3+val x*val y) := by
    have he : (lhs m n:ℝ)-rhs x y ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h)
    rw [test_real hx hy] at he
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (mul_pos (sq_pos_of_pos sPos)
      (sq_pos_of_pos pPos)))
  simp only [low,Bool.and_eq_true,Nat.ble_eq] at hf
  have h := under (k := 79) (h := 25) (p := p) (q := q)
    (by rw [ea]; linarith only [hi hx hx hf.1.1])
    (by rw [eb]; linarith only [hi hy hy hf.1.2])
    (by rw [ea,eb]; exact hi hx hy hf.2) ht
  have hp := lt_of_lt_of_le zero_lt_one (affine_one ha hb ht)
  unfold g
  field_simp
  linarith only [h]

end Inaba13.Fast
