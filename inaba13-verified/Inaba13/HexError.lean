import Inaba13.HexRound
import Inaba13.Grid

/-! The 32-bit coordinates introduce at most 0.0001 of error in each
coordinate at any radius in the plan. The nearest-vertex bounds then
give a geometric tolerance of 148/(128L). -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Fixed
set_option maxHeartbeats 1400000

private lemma coord_approx {v : ℤ} {a : ℝ} {u q : ℕ} (hv : |1000000000000000*a-v| ≤ 180)
    (hu : (u:ℤ) = bits v) (hq : q < 100000) :
    |((q:ℝ)+1/2)*a - (↑((2*q+1)*u):ℝ)/8589934592| ≤ 0.0001 := by
  have he : |a - (bits v:ℝ)/4294967296| ≤ 1/1000000000 := by
    have hb := int_err (v*turnScale) (show (0:ℤ) < scale by decide)
    unfold bits turnScale scale at *
    push_cast at hb
    rw [abs_le] at hv hb ⊢
    constructor <;> linarith
  have hd : (q:ℝ)+1/2 ≤ 100000 := by
    have : (q:ℝ)+1 ≤ 100000 := by exact_mod_cast hq
    linarith
  have hq' : (0:ℝ) ≤ q+1/2 := by positivity
  have hm := mul_le_mul hd he (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg hq',← abs_mul,abs_le,← hu] at hm
  push_cast at hm ⊢
  rw [abs_le]
  constructor <;> linarith

private lemma hex_approx {a b : ℝ} {x y : ℕ}
    (h : y ≤ x) (hx : |a - (x:ℝ)/8589934592| ≤ 0.0001)
    (hy : |b - (y:ℝ)/8589934592| ≤ 0.0001) :
    ‖chart (a-hu x y) (b-hv x y)‖ ≤ 148/128 := by
  have hf := faces x y h
  dsimp only at hf
  simp only [abs_le] at hx hy hf
  apply hex_norm <;> rw [abs_le] <;> constructor <;> linarith

theorem hex_error {L K q i u v : ℕ} (hL : 0 < L) (hq : q < 100000) (hi : i < 2*K)
    (h : v ≤ u) (hu' : (u:ℤ) = bits (scaledX (theta K i)))
    (hv' : (v:ℤ) = bits (scaledY (theta K i))) :
    ‖polarMid L K q i - snap L (site q u v)‖ ≤ 148/(128*(L:ℝ)) := by
  let z := rot (mid K i)
  let a := ((q:ℝ)+1/2)*ux z
  let b := ((q:ℝ)+1/2)*uy z
  let x := (2*q+1)*u
  let y := (2*q+1)*v
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨hx,hy⟩ := xy_error hi
  have he : ‖chart (a-hu x y) (b-hv x y)‖ ≤ 148/128 :=
    hex_approx (Nat.mul_le_mul_left _ h) (coord_approx hx hu' hq) (coord_approx hy hv' hq)
  have hh : (L:ℂ)*(polarMid L K q i - snap L (site q u v)) =
      chart (a-hu x y) (b-hv x y) := by
    have hs : snap L (site q u v) = chart ((hu x y:ℝ)/L) ((hv x y:ℝ)/L) := by
      simp [site,snap,x,y]
    rw [hs]
    change (L:ℂ)*(z*((((q:ℝ)+1/2)/(L:ℝ) : ℝ):ℂ) - _) = _
    apply Complex.ext <;> simp [chart,a,b,ux,uy] <;> field_simp; ring
  rw [← hh,norm_mul,Complex.norm_natCast] at he
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 128*L)]
  linarith only [he]

end Inaba13.Fast
