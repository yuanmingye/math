import Inaba13.Guard

/-! The zero-cost instruction exhibits a lattice translate whose open
unit disk, with the required safety margin, covers the projected ray. -/
noncomputable section
namespace Inaba13.Fast.Frame
open Inaba13.Short Inaba13.Area
set_option maxHeartbeats 1200000

variable {f : Frame} {c : ℂ} {e : ℝ} {x y a b z : ℕ} {k : ℤ × ℤ}

lemma chosen (h : z ≤ 7) : ∃ k, Spot k (choiceX z) (choiceY z) := by
  interval_cases z
  · exact ⟨(0,-1),by constructor <;> decide⟩
  · exact ⟨(1,-1),by constructor <;> decide⟩
  · exact ⟨(2,-1),by constructor <;> decide⟩
  · exact ⟨(0,0),by constructor <;> decide⟩
  · exact ⟨(1,0),by constructor <;> decide⟩
  · exact ⟨(-1,1),by constructor <;> decide⟩
  · exact ⟨(0,1),by constructor <;> decide⟩
  · exact ⟨(1,1),by constructor <;> decide⟩

lemma skip_at (hf : Sound f c e) (hs : Spot k x y) (ha : a ≤ T)
    (hh : f.skipAt x y a = true) :
    0 ≤ line A (lat k-c) (val a) ∧
      (‖lat k-c‖^2+2*e)^2*(3+val a^2) ≤ 3*(line A (lat k-c) (val a))^2 := by
  simp only [skipAt,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,sqr_eq] at hh
  have h : (cross a a:ℝ)*((f.norm x y:ℝ)+10*f.slack)^2 ≤
      3*(P:ℝ)*P*(↑(f.dot x y a - f.offset : ℕ) : ℝ)^2 := by exact_mod_cast hh
  have hp := unit_pos hf
  have he := hf.epos
  rw [norm_eq hf hs,slack_eq hf] at h
  have hj : f.offset ≤ f.dot x y a := by
    by_contra! h'
    rw [Nat.sub_eq_zero_of_le h'.le,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    have hz := cross_pos le_rfl ha
    exact (not_lt_of_ge h) (by positivity)
  rw [Nat.cast_sub hj,dot_eq hf hs ha,cross_eq ha ha] at h
  constructor
  · apply nonneg_of_mul_nonneg_right _ hp
    rw [← dot_eq hf hs ha]
    exact sub_nonneg.mpr (by exact_mod_cast hj)
  · apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos pPos) (sq_pos_of_pos hp))
    linarith only [h]

lemma excluded_paid (hf : Sound f c e) (hab : a ≤ b) (hb : b ≤ T)
    (hz : z ≤ 7) (hh : f.skip (choiceX z) (choiceY z) a b = true) :
    Cone.Paid c e (val a) (val b) (rate (75 *ₙ S)) := by
  obtain ⟨k,hs⟩ := chosen hz
  simp only [skip,Bool.and_eq_true] at hh
  obtain ⟨h₁,h₂⟩ := skip_at hf hs (hab.trans hb) hh.1
  obtain ⟨h₃,h₄⟩ := skip_at hf hs hb hh.2
  rw [show rate (75 *ₙ S) = 1/2 by norm_num [rate,S,Nat.mul_eq]]
  apply Cone.paid_exclude (pair hab hb)
  intro t ht
  apply excluded (Or.inl rfl) hf.epos hf.small (k := k)
  let w := lat k-c
  have he (s : ℝ) : line A (lat k-c) s = affine (2*w.re) (2*yy w) s := by
    rw [yy_line]; unfold affine w; ring
  rw [he] at h₁ h₂ h₃ h₄ ⊢
  have h₅ : 0 ≤ affine (2*w.re) (2*yy w) t := by
    unfold affine at *
    rcases le_total 0 (2*yy w) with h|h
    · linarith only [h₁,mul_le_mul_of_nonneg_left ht.1 h]
    · linarith only [h₃,mul_le_mul_of_nonpos_left ht.2 h]
  have h₆ := over (by norm_num) (by positivity) h₁ h₃ h₂ h₄ ht
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) h₅)
  rw [mul_pow,Real.sq_sqrt (g_pos t).le,g,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact h₆

lemma invalid_paid (c : ℂ) (e : ℝ) (hab : a ≤ b) (hb : b ≤ T) :
    Cone.Paid c e (val a) (val b) (rate bad) := by
  apply Cone.Paid.of_bound (pair hab hb)
  intro t ht
  exact (cheap c e ((pair hab hb).mem ht)).trans (by norm_num [rate,bad,S])

theorem unitFee_sound (hf : Sound f c e) (hab : a ≤ b) (hb : b ≤ T) (z : ℕ) :
    Cone.Paid c e (val a) (val b) (rate (f.unitFee a b z)) := by
  simp only [unitFee,Bool.cond_eq_if,Nat.beq_eq,Nat.ble_eq,Bool.and_eq_true]
  split
  · exact paid_basic c e hab hb
  split
  · exact price_sound hf hab hb
  split
  next h => exact excluded_paid hf hab hb h.1 h.2
  exact invalid_paid c e hab hb

end Inaba13.Fast.Frame
