import Inaba13.RaySound
import Inaba13.HexError

/-! Identification of each packed lookup with the original translation,
rotation and reflection in lattice coordinates. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Fixed
set_option maxHeartbeats 1200000

def load (w : ℕ → ℕ) (L : ℕ) (z : ℤ × ℤ) : ℕ :=
  w (z.1.toNat*L+z.2.toNat)
def wt (w : ℕ → ℕ) (L : ℕ) (z : ℤ × ℤ) : ℤ := (load w L z:ℤ)-S

variable {w : ℕ → ℕ} {L h K rx ry i j q : ℕ}

lemma use_entry (hw : Good L h w) {z : ℤ × ℤ} (hz : Wedge L z) :
    envelopeMean (snap L z) (tol L h) ≤ (wt w L z:ℝ)/10000000 := by
  obtain ⟨h₁,h₂,h₃⟩ := hz
  have hg := hw z.1.toNat z.2.toNat (by omega) (by omega)
  simp only [centre,Int.toNat_of_nonneg h₁,Int.toNat_of_nonneg (h₁.trans h₂),
    Prod.mk.eta,sc,S] at hg
  unfold wt load S
  push_cast
  linarith only [hg]

lemma ord_load (w : ℕ → ℕ) (L i j : ℕ) :
    ordered w L i j = load w L (Fixed.ordered (i:ℤ) (j:ℤ)) := by
  simp only [ordered,Bool.cond_eq_if,Nat.ble_eq,load,Fixed.ordered,Nat.mul_eq,Nat.add_eq]
  split
  next h =>
    have hh : (i:ℤ) ≤ j := by omega
    rw [max_eq_right hh,min_eq_left hh]
    rfl
  next h =>
    have hh : (j:ℤ) ≤ i := by omega
    rw [max_eq_left hh,min_eq_right hh]
    rfl

lemma lookup_eq (w : ℕ → ℕ) (hi : i < L) (hj : j < L) :
    lookup w L i j = load w L (foldCell L i j) := by
  simp only [lookup,Bool.cond_eq_if,Nat.ble_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,foldCell]
  by_cases h₁ : 2*i+j ≤ L
  · rw [if_pos h₁,if_pos (show 2*(i:ℤ)+j ≤ L by omega)]
    rfl
  rw [if_neg h₁,if_neg (show ¬ 2*(i:ℤ)+j ≤ L by omega)]
  by_cases h₂ : 2*L ≤ 2*j+i
  · rw [if_pos h₂,if_pos (show 2*(j:ℤ)+i ≥ 2*(L:ℤ) by omega)]
    rw [← Int.natCast_sub hj.le,← Int.natCast_sub hi.le]
    rfl
  rw [if_neg h₂,if_neg (show ¬ 2*(j:ℤ)+i ≥ 2*(L:ℤ) by omega)]
  by_cases h₃ : j ≤ L-i
  · rw [if_pos h₃,if_pos (show (j:ℤ) ≤ L-i by omega),ord_load,Int.natCast_sub h₃,
      Int.natCast_sub hi.le]
  rw [if_neg h₃,if_neg (show ¬ (j:ℤ) ≤ L-i by omega),ord_load,
    Int.natCast_sub hi.le,Int.natCast_sub (by omega : L ≤ i+j),Int.natCast_add]

lemma access_eq (w : ℕ → ℕ) (hi : i < L) (hj : j < L) :
    access w L i j = load w L (foldCell L (max (i:ℤ) j) (min (i:ℤ) j)) := by
  simp only [access,Bool.cond_eq_if,Nat.ble_eq]
  split
  next h =>
    have hh : (i:ℤ) ≤ j := by omega
    rw [max_eq_right hh,min_eq_left hh,lookup_eq w hj hi]
  next h =>
    have hh : (j:ℤ) ≤ i := by omega
    rw [max_eq_left hh,min_eq_right hh,lookup_eq w hi hj]

lemma position (w : ℕ → ℕ) (hL : 0 < L) (q u v : ℕ) :
    query w L q u v = load w L (rep L (site q u v)) := by
  let x := (2*q+1)*u
  let y := (2*q+1)*v
  change access w L (hu x y % L) (hv x y % L) = _
  rw [access_eq w (Nat.mod_lt _ hL) (Nat.mod_lt _ hL),
      Int.natCast_emod,Int.natCast_emod]
  rfl

end Inaba13.Fast
