import Inaba13.TableSound
import Inaba13.MassTree

/-! Connect the compact nonnegative recurrence to the original integer
Taylor approximation, for arbitrary certified arrays of directions. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Fixed Finset
set_option maxHeartbeats 1600000

lemma pow_int (x n : ℕ) : (powerN x n : ℤ) = term x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (↑(powerN x n * x / (prec*(n+1)) : ℕ) : ℤ) = _
    rw [term_succ,Int.natCast_ediv,Nat.cast_mul,ih,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rfl

lemma both_int (x : ℕ) :
    co x = (cosP x : ℤ) - cosN x ∧ si x = (sinP x : ℤ) - sinN x := by
  have h0 : spin 0 = (1,0) := by decide +kernel
  have h1 : spin 1 = (0,1) := by decide +kernel
  have h2 : spin 2 = (-1,0) := by decide +kernel
  have h3 : spin 3 = (0,-1) := by decide +kernel
  have h4 : spin 4 = (1,0) := by decide +kernel
  have h5 : spin 5 = (0,1) := by decide +kernel
  have h6 : spin 6 = (-1,0) := by decide +kernel
  have h7 : spin 7 = (0,-1) := by decide +kernel
  have h8 : spin 8 = (1,0) := by decide +kernel
  have h9 : spin 9 = (0,1) := by decide +kernel
  have h10 : spin 10 = (-1,0) := by decide +kernel
  have h11 : spin 11 = (0,-1) := by decide +kernel
  have h12 : spin 12 = (1,0) := by decide +kernel
  have h13 : spin 13 = (0,1) := by decide +kernel
  have h14 : spin 14 = (-1,0) := by decide +kernel
  have h15 : spin 15 = (0,-1) := by decide +kernel
  have h16 : spin 16 = (1,0) := by decide +kernel
  have h17 : spin 17 = (0,1) := by decide +kernel
  have h18 : spin 18 = (-1,0) := by decide +kernel
  have h₀ : term (x:ℤ) 0 = ↑prec := rfl
  constructor <;>
    simp only [co,si,sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,cosP,cosN,sinP,sinN,
      Nat.add_eq,Nat.cast_add,pow_int,h₀] <;> ring

lemma theta_int (k i : ℕ) : (thetaN k i : ℤ) = theta k i := by
  simp only [thetaN,Nat.mul_eq,Nat.add_eq,div_eq,Int.natCast_ediv,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]
  rfl

lemma y_int {x : ℕ} (h : sinN x ≤ sinP x) : (numY x:ℤ) = scaledY x := by
  simp only [numY,Nat.mul_eq,div_eq,Nat.sub_eq,Int.natCast_ediv,Nat.cast_mul,Nat.cast_sub h,
    Nat.cast_ofNat,← (both_int x).2]
  rfl

lemma x_int {x : ℕ} (hy : sinN x ≤ sinP x) (hx : cosN x + numY x ≤ cosP x) :
    (numX x:ℤ) = scaledX x := by
  simp only [numX,Nat.sub_eq,Nat.add_eq,div_eq,Int.natCast_ediv,Nat.cast_sub hx,
    Nat.cast_add,Nat.cast_ofNat,← sub_sub,← (both_int x).1,y_int hy]
  rfl

lemma bits_int (x : ℕ) : (bitsN x:ℤ) = bits x := by
  simp only [bitsN,Nat.mul_eq,div_eq,Int.natCast_ediv,Nat.cast_mul]
  rfl

variable {K rx ry i L q : ℕ}

lemma step_all (f : ℕ → Bool) {n : ℕ}
    (h : Nat.rec (motive := fun _ => Bool) true (fun k v => f k && v) n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && Nat.rec (motive := fun _ => Bool) true (fun k v => f k && v) n) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
    · rw [he]; exact h.1
    exact ih h.2 hl

lemma rays_int (hr : checkRays K rx ry = true) (hi : i < 2*K) :
    rayNumber ry i ≤ rayNumber rx i ∧
    (rayNumber rx i:ℤ) = bits (scaledX (theta K i)) ∧
    (rayNumber ry i:ℤ) = bits (scaledY (theta K i)) := by
  have h := step_all (checkRay K rx ry) hr hi
  simp only [checkRay,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.add_eq] at h
  obtain ⟨⟨⟨⟨hy,hx⟩,ho⟩,he⟩,hf⟩ := h
  refine ⟨ho,?_⟩
  rw [← he,← hf,bits_int,bits_int,x_int hy hx,y_int hy,theta_int]
  exact ⟨rfl,rfl⟩

end Inaba13.Fast
