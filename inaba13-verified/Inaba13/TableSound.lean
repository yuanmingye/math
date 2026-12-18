import Inaba13.Rows
import Inaba13.PaidCell

/-! Decode a finite table as a total upper bound on the triangular sector.
The default entry has a geometric proof even when a segment is empty or
the binary lookup tree sends a query to an unrelated segment. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Short Inaba13.Area
open MeasureTheory
set_option maxHeartbeats 1400000

lemma limit_ok (c : ℂ) (e : ℝ) : envelopeMean c e + 1 ≤ sc limit := by
  have side (n : ℂ) (hn : Axis n) : Reflect.amount c e n ≤ 1.64 := by
    have h : Cone.Paid (Cone.localC n c) e (-1) 1 0.82 := by
      apply Cone.Paid.of_bound ⟨le_rfl,by norm_num,le_rfl⟩
      intro t ht
      have hm : Area.cap t ≤ 79/75*g t := min_le_right ..
      linarith [basic_at (Cone.localC n c) e ht,g_le t]
    unfold Reflect.amount
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [Cone.rotate_slice hn]
    exact h.trans (by norm_num)
  have h := mean_upper c e
  rw [Reflect.amount_eq] at h
  norm_num [sc,limit,S]
  linarith only [h,side A (by simp [Axis]),side B (by simp [Axis]),side C (by simp [Axis]),
    side (-A) (by simp [Axis]),side (-B) (by simp [Axis]),side (-C) (by simp [Axis])]

lemma sc_mono {m n : ℕ} (h : m ≤ n) : sc m ≤ sc n :=
  div_le_div_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast h) sPos.le

def Good (L h : ℕ) (w : ℕ → ℕ) :=
  ∀ i j : ℕ, j ≤ i → 2*i+j ≤ L →
    envelopeMean (centre L i j) (tol L h) + 1 ≤ sc (w (i*L+j))

variable {L h b n data : ℕ} {c w : ℕ → ℕ}

lemma cells_at (ht : cells L h b n data c = true) {x : ℕ} (hx : x < n) :
    word data x = 0 ∨
    pay L h ((b+x)/L) ((b+x)%L) (c x) + word data x ≤ limit := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (((word data n =ₙ 0) || (pay L h ((b+n)/L) ((b+n)%L)
      (c n) +ₙ word data n ≤ₙ limit)) && cells L h b n data c) = true at ht
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.add_eq] at ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with hh|hh
    · exact hh.symm ▸ ht.1
    exact ih ht.2 hh

lemma leaf_ok (hp : 0 < L) (he : 0 < tol L h) (hd : tol L h ≤ 1/20)
    (ht : cells L h b n data c = true) : Good L h (leaf b n data) := by
  intro i j hj hi
  simp only [leaf,Bool.cond_eq_if,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.sub_eq]
  split
  next h' =>
    let u := i*L+j-b
    have hx : u < n := by unfold u; omega
    have h₀ : b+u = L*i+j := by rw [Nat.mul_comm L]; unfold u; omega
    have hl : j < L := by omega
    rcases cells_at ht hx with h₁|h₁
    · change _ ≤ sc (limit - word data u)
      rw [h₁,Nat.sub_zero]
      exact limit_ok _ _
    rw [h₀,Nat.mul_add_div hp,Nat.mul_add_mod,Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl,
      Nat.add_zero] at h₁
    apply (pay_sound hp hj hi he hd (c u)).trans
    apply sc_mono
    change pay L h i j (c u) ≤ limit - word data u
    omega
  exact limit_ok _ _

theorem Certified.good (ht : Certified L h w)
    (hp : 0 < L) (he : 0 < tol L h) (hd : tol L h ≤ 1/20) : Good L h w := by
  induction ht with
  | block _ _ _ _ h => exact leaf_ok hp he hd h
  | fork pivot _ _ hl hr =>
    intro i j hj hi
    rw [join,Bool.cond_eq_if]
    split
    · exact hl i j hj hi
    exact hr i j hj hi

end Inaba13.Fast
