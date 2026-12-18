import Inaba13.Binary
import Inaba13.Pade

/-! Relate the integer quadrature to the continuous integral. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Area
open MeasureTheory
set_option maxHeartbeats 1000000

lemma div_eq (x y : ℕ) : x /ₙ y = x / y := rfl
lemma small_eq (x y : ℕ) : small x y = min x y := by
  simp only [small,Bool.cond_eq_if,Nat.ble_eq,min_def]
lemma large_eq (x y : ℕ) : large x y = max x y := by
  simp only [large,Bool.cond_eq_if,Nat.ble_eq,max_def]
lemma sqr_eq (x : ℕ) : sqr x = x^2 := by rw [sq]; rfl
lemma sub_nat (x y : ℕ) : (x:ℝ)-y ≤ (↑(x-y : ℕ) : ℝ) := by
  rcases le_total y x with h|h
  · rw [Nat.cast_sub h]
  · have h' : (x:ℝ) ≤ y := by exact_mod_cast h
    exact (sub_nonpos.mpr h').trans (by positivity)
lemma ceil_mul (x : ℕ) {y : ℕ} (h : 0 < y) : x ≤ ((x+y-1)/y)*y := by
  have g := Nat.lt_mul_div_succ (x+y-1) h
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm y] at g
  omega
lemma le_ceil {x y : ℕ} (h : (0:ℝ) < y) : (x:ℝ)/y ≤ ↑(x/y + 1 : ℕ) := by
  have hp : 0 < y := by exact_mod_cast h
  rw [div_le_iff₀ h,mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ x hp).le
lemma floor_le {x y : ℕ} (h : (0:ℝ) < y) : (↑(x/y : ℕ) : ℝ) ≤ (x:ℝ)/y := by
  rw [le_div_iff₀ h]
  exact_mod_cast Nat.div_mul_le_self x y

lemma pPos : (0:ℝ) < P := by norm_num [P]
lemma sPos : (0:ℝ) < S := by norm_num [S]
lemma tTwo : (T:ℝ) = 2*P := by norm_num [P,T]

def val (a : ℕ) : ℝ := (a:ℝ)/P - 1
def sc (a : ℕ) : ℝ := (a:ℝ)/S
def rate (w : ℕ) : ℝ := (w:ℝ)/(150*S)

lemma val_zero : val 0 = -1 := by simp [val]
lemma val_end : val T = 1 := by norm_num [val,T,P]

variable {a b : ℕ}
lemma val_mono (h : a ≤ b) : val a ≤ val b := by
  unfold val
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (show (a:ℝ) ≤ b by exact_mod_cast h) pPos.le) _
lemma pair (hab : a ≤ b) (hb : b ≤ T) : Cone.Interval (val a) (val b) :=
  ⟨val_zero ▸ val_mono (Nat.zero_le _),val_mono hab,val_end ▸ val_mono hb⟩
lemma delta (a b : ℕ) : val b - val a = ((b:ℝ)-a)/P := by unfold val; ring

lemma cross_eq (ha : a ≤ T) (hb : b ≤ T) :
    (cross a b:ℝ) = (P:ℝ)^2*(3+val a*val b) := by
  have hp := pPos
  have h₁ : P*(a+b) ≤ 4*P*P+a*b := by
    have he : a+b ≤ 4*P := by unfold T at ha hb; unfold P; omega
    nlinarith [Nat.mul_le_mul_left P he]
  simp only [cross,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.cast_sub h₁]
  push_cast
  unfold val
  field_simp
  ring

lemma gap_eq (h : a ≤ b) : (gapP a b : ℝ) = (P:ℝ)^2*(val b-val a) := by
  have hp := pPos
  simp only [gapP,Nat.sub_eq,Nat.mul_eq,Nat.cast_mul,Nat.cast_sub h,delta]
  field_simp

lemma cross_pos (hab : a ≤ b) (hb : b ≤ T) : (0:ℝ) < cross a b := by
  rw [cross_eq (hab.trans hb) hb]
  exact mul_pos (sq_pos_of_pos pPos) (trans_pos (pair hab hb) ⟨val_mono hab,le_rfl⟩)

lemma trans_eq (hab : a ≤ b) (hb : b ≤ T) :
    trans (val a) (val b) = (gapP a b:ℝ)/(cross a b) := by
  rw [gap_eq hab,cross_eq (hab.trans hb) hb,mul_div_mul_left _ _ (pow_ne_zero _ pPos.ne')]
  rfl

lemma length_eq (hab : a ≤ b) : (val b-val a)*(P:ℝ)^2 = (gapP a b:ℝ) :=
  (mul_comm _ _).trans (gap_eq hab).symm

theorem avg_upper (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in val a..val b, g t) ≤ (val b-val a)*sc (up a b) := by
  have hp := pPos
  have hs := sPos
  have hx := cross_pos hab hb
  have hi := (pair hab hb).ord
  refine (sandwich (pair hab hb)).2.trans ?_
  have hv : 3*(S:ℝ)*P*P*(5*(cross a b:ℝ)^2+4*(gapP a b:ℝ)^2) /
      ((cross a b:ℝ)*(5*(cross a b:ℝ)^2+9*(gapP a b:ℝ)^2)) ≤ (up a b:ℝ) := by
    simp only [up,Nat.add_eq,Nat.mul_eq,sqr_eq,div_eq]
    apply le_trans _ (le_ceil (by push_cast; positivity))
    push_cast
    exact le_rfl
  unfold sc
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hv hs.le) (sub_nonneg.mpr hi))
  rw [trans_eq hab hb]
  unfold above
  rw [show val b - val a = (gapP a b:ℝ)/(P:ℝ)^2 from (eq_div_iff (pow_ne_zero _ hp.ne')).mpr (length_eq hab)]
  apply le_of_eq
  field_simp

theorem avg_lower (hab : a ≤ b) (hb : b ≤ T) :
    (val b-val a)*sc (down a b) ≤ (∫ t in val a..val b, g t) := by
  have hp := pPos
  have hs := sPos
  have hx := cross_pos hab hb
  have hi := (pair hab hb).ord
  refine le_trans ?_ (sandwich (pair hab hb)).1
  have hv : (down a b:ℝ) ≤ 3*(S:ℝ)*P*P*(cross a b:ℝ) /
      ((cross a b:ℝ)^2+(gapP a b:ℝ)^2) := by
    simp only [down,Nat.add_eq,Nat.mul_eq,sqr_eq,div_eq]
    apply le_trans (floor_le (by push_cast; positivity))
    push_cast
    exact le_rfl
  unfold sc
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hv hs.le) (sub_nonneg.mpr hi))
  rw [trans_eq hab hb]
  unfold belowG
  rw [show val b - val a = (gapP a b:ℝ)/(P:ℝ)^2 from (eq_div_iff (pow_ne_zero _ hp.ne')).mpr (length_eq hab)]
  apply le_of_eq
  field_simp

end Inaba13.Fast
