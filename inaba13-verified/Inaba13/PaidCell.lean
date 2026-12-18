import Inaba13.Packed
noncomputable section
namespace Inaba13.Fast
open Inaba13.Short Inaba13.Area Inaba13.Fixed
open Frame

set_option maxHeartbeats 2600000

variable {L h i j : ℕ} {c n : ℂ}
def centre (L i j : ℕ) := snap L (i,j)
def tol (L h : ℕ) := (h:ℝ)/(128*L)

lemma std (hj : j ≤ i) (hi : 2*i+j ≤ L) : Wedge L (i,j) := by
  unfold Wedge; dsimp; omega

lemma orbital (hp : 0 < L) (hc : ‖c‖ ≤ 1.2)
    (he : 0 < tol L h) (hd : tol L h ≤ 1/20) (hn : Axis n)
    (X Y : ℕ) (hx : X ≤ 4*L) (hy : Y ≤ 4*L) (w : ℕ)
    (hxy : (X:ℝ) = (2+(Cone.localC n c).re)*L ∧
      (Y:ℝ) = (2+yy (Cone.localC n c))*L) :
    Reflect.amount c (tol L h) n ≤ totalRate (bill ⟨L,h,X,Y⟩ w) := by
  apply rotated hn
  exact ⟨hp,hxy.1,hxy.2,hx,hy,by rwa [Cone.local_norm hn],he,hd,by
    change 128*(L:ℝ)*tol L h = h
    unfold tol
    field_simp⟩

lemma fee_bound (hp : 0 < L) (hj : j ≤ i) (hi : 2*i+j ≤ L)
    (he : 0 < tol L h) (hd : tol L h ≤ 1/20) (w : ℕ) :
    envelopeMean (centre L i j) (tol L h) + 1 ≤ totalRate (fee L h i j w)/6 := by
  have hc : ‖centre L i j‖ ≤ 1.2 := wedge_size hp (std hj hi)
  let w1 := rest w
  let w2 := rest w1
  let w3 := rest w2
  let w4 := rest w3
  let w5 := rest w4
  have h0 := orbital hp hc he hd (n := A) (by simp [Axis])
    (2*L+(2*i+j)) (2*L+j) (by omega) (by omega) (w := w) (by
      constructor <;> simp only [centre,snap,chart,yy,Cone.localC,U,V,A] <;>
        push_cast <;> field_simp <;> ring_nf)
  have h1 := orbital hp hc he hd (n := B) (by simp [Axis])
    (2*L+(i+2*j)) (2*L-i) (by omega) (by omega) (w := w1) (by
      constructor <;> simp only [centre,snap,chart,yy,Cone.localC,U,V,B,
        Nat.cast_sub (show i ≤ 2*L by omega)] <;>
        push_cast <;> field_simp <;> ring_nf
      rw [rt]
      ring)
  have h2 := orbital hp hc he hd (n := C) (by simp [Axis])
    (2*L+j-i) (2*L-(i+j)) (by omega) (by omega) (w := w2) (by
      constructor <;> simp only [centre,snap,chart,yy,Cone.localC,U,V,C,
        Nat.cast_sub (show i ≤ 2*L+j by omega),
        Nat.cast_sub (show i+j ≤ 2*L by omega)] <;>
        push_cast <;> field_simp <;> ring_nf
      rw [rt]
      ring)
  have h3 := orbital hp hc he hd (n := -A) (by simp [Axis])
    (2*L-(2*i+j)) (2*L-j) (by omega) (by omega) (w := w3) (by
      constructor <;> simp only [centre,snap,chart,yy,Cone.localC,U,V,A,Complex.neg_re,Complex.neg_im,
        Nat.cast_sub (show 2*i+j ≤ 2*L by omega),
        Nat.cast_sub (show j ≤ 2*L by omega)] <;>
        push_cast <;> field_simp <;> ring_nf)
  have h4 := orbital hp hc he hd (n := -B) (by simp [Axis])
    (2*L-(i+2*j)) (2*L+i) (by omega) (by omega) (w := w4) (by
      constructor <;> simp only [centre,snap,chart,yy,Cone.localC,U,V,B,Complex.neg_re,Complex.neg_im,
        Nat.cast_sub (show i+2*j ≤ 2*L by omega)] <;>
        push_cast <;> field_simp <;> ring_nf
      rw [rt]
      ring)
  have h5 := orbital hp hc he hd (n := -C) (by simp [Axis])
    (2*L+i-j) (2*L+(i+j)) (by omega) (by omega) (w := w5) (by
      constructor <;> simp only [centre,snap,chart,yy,Cone.localC,U,V,C,Complex.neg_re,Complex.neg_im,
        Nat.cast_sub (show j ≤ 2*L+i by omega)] <;>
        push_cast <;> field_simp <;> ring_nf
      rw [rt]
      ring)
  apply (mean_upper _ _).trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Reflect.amount_eq]
  simp only [fee,totalRate,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.cast_add]
  unfold totalRate at h0 h1 h2 h3 h4 h5
  dsimp only [w1,w2,w3,w4,w5] at h1 h2 h3 h4 h5
  simp only [add_div,add_assoc]
  exact add_le_add h0 (add_le_add h1 (add_le_add h2 (add_le_add h3 (add_le_add h4 h5))))

theorem pay_sound (hp : 0 < L) (hj : j ≤ i) (hi : 2*i+j ≤ L)
    (he : 0 < tol L h) (hd : tol L h ≤ 1/20) (w : ℕ) :
    envelopeMean (centre L i j) (tol L h) + 1 ≤ sc (pay L h i j w) := by
  apply (fee_bound hp hj hi he hd w).trans
  have hh : fee L h i j w ≤ pay L h i j w * (900*P) :=
    ceil_mul _ (by norm_num [P])
  have hr : (fee L h i j w:ℝ) ≤ (pay L h i j w:ℝ)*(900*P) := by exact_mod_cast hh
  have hs := sPos
  have ht := pPos
  unfold totalRate sc
  field_simp
  linarith only [hr]

end Inaba13.Fast
