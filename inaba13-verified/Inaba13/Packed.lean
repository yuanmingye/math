import Inaba13.Exclusion
import Inaba13.RatCell

/-! Replay the two packed streams of lengths and endpoints and recover
the upper bound on the continuous integral over one side. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Short Inaba13.Area
open MeasureTheory
set_option maxHeartbeats 1200000

def totalRate (z : ℕ) := (z:ℝ)/(150*S*P)

namespace Frame
variable {f : Frame} {c : ℂ} {e : ℝ} {a b : ℕ}

lemma add_pieces (w z : ℕ) (hab : a ≤ b) :
    (val b-val a)*rate w+totalRate z = totalRate ((b -ₙ a) *ₙ w +ₙ z) := by
  have hs := sPos
  have hp := pPos
  simp only [rate,totalRate,delta,Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Nat.cast_add,
    Nat.cast_mul,Nat.cast_sub hab]
  field_simp

lemma invalid_tail (c : ℂ) (e : ℝ) (ha : a ≤ T) :
    (∫ t in val a..1, slice A c e t) ≤ totalRate bad := by
  have hi := pair ha le_rfl
  rw [val_end] at hi
  have hh : Cone.Paid c e (val a) 1 7 :=
    Cone.Paid.of_bound hi fun _ ht => cheap c e (hi.mem ht)
  apply le_trans hh
  norm_num [totalRate,bad,S,P]
  linarith [hi.left]

lemma run_sound (hf : Sound f c e) (n w : ℕ) (ha : a ≤ T) :
    (∫ t in val a..1, slice A c e t) ≤ totalRate (f.run n a w) := by
  induction n generalizing a w with
  | zero =>
    change _ ≤ totalRate (bif a =ₙ T then 0 else bad)
    simp only [Bool.cond_eq_if,Nat.beq_eq]
    split
    next he => rw [he,val_end,intervalIntegral.integral_same]; simp [totalRate]
    exact invalid_tail c e ha
  | succ n ih =>
    let b := w &ₙ 8388607
    let k := (w >>ₙ 23) &ₙ 15
    change _ ≤ totalRate (bif (a ≤ₙ b) && (b ≤ₙ T) then
        (b -ₙ a) *ₙ f.unitFee a b k +ₙ f.run n b (w >>ₙ 27) else bad)
    simp only [Bool.cond_eq_if,Bool.and_eq_true,Nat.ble_eq]
    split
    next h =>
      obtain ⟨hab,hb⟩ := h
      have hi := pair hab hb
      rw [← add_pieces _ _ hab,← intervalIntegral.integral_add_adjacent_intervals
        (slice_between A c e hi.left hi.ord hi.right)
        (slice_between A c e (hi.left.trans hi.ord) hi.right le_rfl)]
      exact add_le_add (unitFee_sound hf hab hb k) (ih _ hb)
    exact invalid_tail c e ha

lemma bill_sound (hf : Sound f c e) (w : ℕ) :
    (∫ t in Set.Icc (-1:ℝ) 1, slice A c e t) ≤ totalRate (f.bill w) := by
  have hi := run_sound hf (w &ₙ 255) (w >>ₙ 8) (Nat.zero_le T)
  rw [val_zero] at hi
  rwa [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]

lemma rotated {n : ℂ} (hn : Axis n) (hf : Sound f (Cone.localC n c) e) (w : ℕ) :
    Reflect.amount c e n ≤ totalRate (f.bill w) := by
  unfold Reflect.amount
  simp_rw [Cone.rotate_slice hn]
  exact bill_sound hf w

end Frame
end Inaba13.Fast
