import Inaba13.Pricing

/-! The coordinate encoding uses a shift of two in each lattice coordinate.
The eight candidate neighbours have encoded coordinates in
{1,3,5} × {1,3} and {2,4} × {2}. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Short Inaba13.Area
set_option maxHeartbeats 1200000

def yy (v : ℂ) := v.im / Real.sqrt 3

lemma yy_norm (v : ℂ) : ‖v‖^2 = v.re^2+3*(yy v)^2 := by
  rw [ns,yy,div_pow,rt]
  ring

lemma yy_line (v : ℂ) (t : ℝ) : line A v t = 2*(v.re+yy v*t) := by
  simp [line,U,V,A,yy]

lemma yy_lat (c : ℂ) (k) : yy (lat k-c) = (k.2:ℝ) - yy c := by
  simp [yy,lat,chart]
  field_simp

lemma re_lat (c : ℂ) (k) : (lat k-c).re = 2*(k.1:ℝ)+k.2-c.re := rfl

structure Spot (k : ℤ × ℤ) (x y : ℕ) : Prop where
  fst : (x:ℤ) = 2*k.1+k.2+2
  snd : (y:ℤ) = k.2+2
  le : y ≤ 3

structure Sound (f : Frame) (c : ℂ) (e : ℝ) : Prop where
  positive : 0 < f.L
  hx : (f.X:ℝ) = (2+c.re)*f.L
  hy : (f.Y:ℝ) = (2+yy c)*f.L
  xmax : f.X ≤ 4*f.L
  ymax : f.Y ≤ 4*f.L
  size : ‖c‖ ≤ 1.2
  epos : 0 < e
  small : e ≤ 1/20
  radius : 128*f.L*e = (f.h:ℝ)

namespace Frame

def unit (f : Frame) : ℝ := 640*(T:ℝ)*f.L^2
variable {f : Frame} {x y a : ℕ} {c : ℂ} {e : ℝ} {k : ℤ × ℤ}

lemma unit_pos (hf : Sound f c e) : 0 < f.unit := by
  have hp := hf.positive
  unfold unit T; positivity

lemma slack_eq (hf : Sound f c e) : (f.slack:ℝ) = f.unit*e/5 := by
  simp only [slack,unit,Nat.mul_eq,Nat.cast_mul,← hf.radius]
  ring

lemma xdiff (hf : Sound f c e) (hs : Spot k x y) :
    x*(f.L:ℝ)-f.X = f.L*(lat k-c).re := by
  have hx : (x:ℝ) = 2*k.1+k.2+2 := by exact_mod_cast hs.fst
  rw [hx,hf.hx,re_lat]
  ring

lemma ydiff (hf : Sound f c e) (hs : Spot k x y) :
    y*(f.L:ℝ)-f.Y = f.L*yy (lat k-c) := by
  have hy : (y:ℝ) = k.2+2 := by exact_mod_cast hs.snd
  rw [hy,hf.hy,yy_lat]
  ring

lemma sub_sq (u v : ℕ) : (↑(sqr ((u-v)+(v-u))) : ℝ) = ((u:ℝ)-v)^2 := by
  rw [sqr_eq,Nat.cast_pow]
  rcases le_total u v with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

lemma norm_eq (hf : Sound f c e) (hs : Spot k x y) :
    (f.norm x y:ℝ) = f.unit*‖lat k-c‖^2 := by
  simp only [norm,unit,dx,dy,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.cast_mul,Nat.cast_add,
    sub_sq,Nat.cast_ofNat,xdiff hf hs,ydiff hf hs]
  rw [yy_norm]
  ring

lemma dot_eq (hf : Sound f c e) (hs : Spot k x y) (ha : a ≤ T) :
    (f.dot x y a:ℝ) - f.offset = f.unit * line A (lat k-c) (val a) := by
  have h₁ : f.X+y*f.L ≤ (8+x)*f.L+f.Y := by
    rw [add_mul]
    have h := Nat.mul_le_mul_right f.L hs.le
    have := hf.xmax
    omega
  have h₂ : f.X+f.Y ≤ (8+x+y)*f.L := by
    rw [add_mul,add_mul]
    have := hf.xmax
    have := hf.ymax
    omega
  simp only [dot,offset,left,right,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.cast_sub ha,
    Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [unit,yy_line,val,tTwo]
  have hp := pPos
  field_simp
  linear_combination (norm := ring)
    2560 * (f.L:ℝ)*P * (xdiff hf hs) +
    2560 * (f.L:ℝ)*(a-P : ℝ) * (ydiff hf hs)

end Frame

def Room (k : ℤ × ℤ) := -1 ≤ 2*k.1+k.2 ∧ 2*k.1+k.2 ≤ 3 ∧ -1 ≤ k.2 ∧ k.2 ≤ 1

lemma outside {k : ℤ × ℤ} {c : ℂ} {e t : ℝ} (hc : ‖c‖ ≤ 1.2)
    (he : e ≤ 1/20) (ht : t ∈ Set.Icc (-1:ℝ) 1) (hk : ¬ Room k) :
    0 ≤ denom (lat k-c) e ∧ line A (lat k-c) t ≤ denom (lat k-c) e := by
  have hx₀ := abs_le.mp ((Complex.abs_re_le_norm c).trans hc)
  have hy₀ : -0.7 ≤ yy c ∧ yy c ≤ 0.7 := by
    have hy : 3*(yy c)^2 ≤ 1.2^2 := by
      nlinarith only [yy_norm c,norm_nonneg c,hc,sq_nonneg c.re]
    constructor <;> nlinarith
  let u := (lat k-c).re
  let v := yy (lat k-c)
  have hv : v*t ≤ |v| := by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h]; nlinarith [ht.2]
    · rw [abs_of_nonpos h]; nlinarith [ht.1]
  have hu : u ≤ -0.8 ∨ 2.8 ≤ u ∨ 1.3 ≤ |v| := by
    by_cases hl : 2*k.1+k.2 ≤ -2
    · have hh : 2*(k.1:ℝ)+k.2 ≤ -2 := by exact_mod_cast hl
      left; unfold u; rw [re_lat]; linarith
    by_cases hr : 4 ≤ 2*k.1+k.2
    · have hh : 4 ≤ 2*(k.1:ℝ)+k.2 := by exact_mod_cast hr
      right; left; unfold u; rw [re_lat]; linarith
    right; right; unfold v; rw [yy_lat]
    unfold Room at hk
    rcases show k.2 ≤ -2 ∨ 2 ≤ k.2 by omega with h|h
    · have hh : (k.2:ℝ) ≤ -2 := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have hh : 2 ≤ (k.2:ℝ) := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  unfold denom
  rw [yy_norm,yy_line]
  change 0 ≤ u^2+3*v^2-12/5*e ∧ 2*(u+v*t) ≤ u^2+3*v^2-12/5*e
  have hs := sq_abs v
  rcases hu with h|h|h <;> constructor <;>
    nlinarith [sq_nonneg (3*|v|-1),sq_nonneg (u-1)]

end Inaba13.Fast
