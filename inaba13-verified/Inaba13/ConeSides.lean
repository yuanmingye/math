import Inaba13.ConeExclude

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000


variable {a b m : ℤ} {t j : ℝ} {u : Profile} {c : ℂ}

lemma line_pos (c : ℂ) (t : ℝ) :
    16384^4*line A (2*B-c) t = 2*16384^4*(1+t)+proj c t := by
  unfold line U V proj X Y
  simp [A,B]
  field_simp
  ring

lemma line_neg (c : ℂ) (t : ℝ) :
    16384^4*line A (2*(-C)-c) t = 2*16384^4*(1-t)+proj c t := by
  unfold line U V proj X Y
  simp [A,C]
  field_simp
  ring

lemma sq_pos_face (c : ℂ) :
    J (2*B-c) = 4*16384^4+16384^2*(X c+3*Y c)+J c := by
  unfold J
  rw [norm_sub_rev,sub_unit b_unit]
  simp [B,U,X,Y]
  field_simp
  ring_nf
  rw [rt]
  ring

lemma sq_neg_face (c : ℂ) :
    J (2*(-C)-c) = 4*16384^4+16384^2*(X c-3*Y c)+J c := by
  unfold J
  rw [norm_sub_rev,sub_unit (show ‖-C‖ = 1 by simp [c_unit])]
  simp [C,U,X,Y]
  field_simp
  ring_nf
  rw [rt]
  ring

lemma ybound (hc : ‖c‖ ≤ 1/16) : -1/16 ≤ c.im/Real.sqrt 3 ∧ c.im/Real.sqrt 3 ≤ 1/16 := by
  have hs : 1 ≤ Real.sqrt 3 := by nlinarith [rt,Real.sqrt_nonneg 3]
  have h := abs_le.mp ((Complex.abs_im_le_norm c).trans hc)
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [h.1,h.2]

def OK (c n : ℂ) (m : ℤ) (t : ℝ) :=
  1000000*(16384^4*line A (2*n-c) t) ≤ (m:ℝ)*(J (2*n-c)-3*16384)

lemma ok_ax (hf : Frame u c j) (ht : t ∈ Set.Icc (tval a) (tval b))
    (hs : safe u a b m) : OK c A m t := by
  obtain ⟨hm,_,he,_⟩ := hs
  have hm' : (1000000:ℝ) ≤ m := by unfold N at hm; exact_mod_cast hm
  have h : 1000000*(nearMax u a b:ℝ) ≤ (m:ℝ)*(4*16384^4+2*16384^2*(u.x:ℝ)+u.low) := by
    unfold N down D at he; exact_mod_cast he
  unfold OK
  rw [line_ax,sq_ax]
  have hp := (side_span hf ht).2
  unfold proj
  linarith only [h,hp,mul_le_mul_of_nonneg_left hf.low (show 0 ≤ (m:ℝ) by linarith),
    mul_le_mul_of_nonneg_left hf.x (show 0 ≤ 2*(m:ℝ)-1000000 by linarith)]

lemma ok_pos (hf : Frame u c j) (ht : t ∈ Set.Icc (tval a) (tval b))
    (hb : b ≤ D) (hs : safe u a b m) : OK c B m t := by
  obtain ⟨hm,_,_,he,_⟩ := hs
  have hm' : (1000000:ℝ) ≤ m := by unfold N at hm; exact_mod_cast hm
  have hb' : (b:ℝ) ≤ 16384 := by unfold D at hb; exact_mod_cast hb
  have h : 1000000*(2*16384^3*(16384+(b:ℝ))+16384^2*(u.x:ℝ)+16384*(u.y:ℝ)*b) ≤
      (m:ℝ)*(4*16384^4+16384^2*((u.x:ℝ)+3*u.y)+u.low) := by
    unfold N D at he; exact_mod_cast he
  unfold OK
  rw [line_pos,sq_pos_face]
  have ht' : 0 ≤ 2*16384^2+Y c := by unfold Y; linarith [(ybound hf.size).2]
  unfold proj
  linarith only [h,mul_le_mul_of_nonneg_left (t_range ht).2 ht',
    mul_le_mul_of_nonneg_left hf.low (show 0 ≤ (m:ℝ) by linarith),
    mul_le_mul_of_nonneg_left hf.x (show 0 ≤ (m:ℝ)-1000000 by linarith),
    mul_le_mul_of_nonneg_left hf.y (show 0 ≤ 3*16384*(m:ℝ)-1000000*b by linarith)]

lemma ok_neg (hf : Frame u c j) (ht : t ∈ Set.Icc (tval a) (tval b))
    (ha : -D ≤ a) (hs : safe u a b m) : OK c (-C) m t := by
  obtain ⟨hm,_,_,_,he⟩ := hs
  have hm' : (1000000:ℝ) ≤ m := by unfold N at hm; exact_mod_cast hm
  have ha' : -(16384:ℝ) ≤ a := by unfold D at ha; exact_mod_cast ha
  have h : 1000000*(2*16384^3*(16384-(a:ℝ))+16384^2*(u.x:ℝ)+16384*(u.z:ℝ)*a) ≤
      (m:ℝ)*(4*16384^4+16384^2*((u.x:ℝ)-3*u.z)+u.low) := by
    unfold N D at he; exact_mod_cast he
  unfold OK
  rw [line_neg,sq_neg_face]
  have ht' : 0 ≤ 2*16384^2-Y c := by unfold Y; linarith [(ybound hf.size).1]
  unfold proj
  linarith only [h,mul_le_mul_of_nonneg_left (t_range ht).1 ht',
    mul_le_mul_of_nonneg_left hf.low (show 0 ≤ (m:ℝ) by linarith),
    mul_le_mul_of_nonneg_left hf.x (show 0 ≤ (m:ℝ)-1000000 by linarith),
    mul_le_mul_of_nonneg_left hf.z (show 0 ≤ 3*16384*(m:ℝ)+1000000*a by linarith)]

end Inaba13.Cone
