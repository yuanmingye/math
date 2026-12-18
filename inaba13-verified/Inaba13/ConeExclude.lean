import Inaba13.ConeFrame

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000


variable {a b : ℤ} {t j : ℝ} {u : Profile} {c : ℂ}

lemma eps_pos : 0 < eps := by norm_num [eps]
lemma eps_small : eps ≤ 1/20 := by norm_num [eps]
lemma aa : Axis A := by simp [Axis]

lemma line_zero (c : ℂ) (t : ℝ) :
    16384^4*line A (0-c) t = proj c t := by
  simp [line,A,U,V,proj,X,Y]
  ring

lemma line_ax (c : ℂ) (t : ℝ) :
    16384^4*line A (2*A-c) t = 4*16384^4+proj c t := by
  simp [line,A,U,V,proj,X,Y]
  ring

lemma sq_ax (c : ℂ) :
    J (2*A-c) = 4*16384^4+2*16384^2*X c+J c := by
  unfold J
  rw [norm_sub_rev,sub_unit a_unit]
  simp [A,U,X]
  ring

lemma side_span (hf : Frame u c j) (ht : t ∈ Set.Icc (tval a) (tval b)) :
    (nearMin u a b:ℝ) ≤ 4*16384^4+16384^2*((u.xmax:ℝ)+Y c*t) ∧
    4*16384^4+16384^2*((u.x:ℝ)+Y c*t) ≤ (nearMax u a b:ℝ) := by
  obtain ⟨d,hd,hy⟩ := as_mix (show Y c ∈ Set.Icc (u.y:ℝ) u.z from ⟨hf.y,hf.z⟩)
  have hs (x : ℤ) := rect (p := 4*16384^4+16384^2*(x:ℝ)) (q := 16384*(u.y:ℝ))
    (r := 4*16384^4+16384^2*(x:ℝ)) (s := 16384*(u.z:ℝ)) hd
    (show 16384*t ∈ Set.Icc (a:ℝ) b from t_range ht)
  constructor
  · have h := (hs u.xmax).1
    rw [hy]
    unfold nearMin sideHi D
    push_cast
    unfold mix at h ⊢
    norm_num only at h ⊢
    linarith only [h]
  · have h := (hs u.x).2
    rw [hy]
    unfold nearMax side D
    push_cast
    unfold mix at h ⊢
    norm_num only at h ⊢
    linarith only [h]

lemma skip_of_scaled {k : ℤ × ℤ} (ht : t ∈ Set.Icc (tval a) (tval b))
    (he : (6*16384^2+(big a b:ℝ))*(J (lat k-c)+2*16384) ≤
      6*16384^2*(16384^4*line A (lat k-c) t)) :
    Cut A c eps t (g t) (g t) := by
  apply excluded aa eps_pos eps_small (k := k)
  have h₁ : (1+t^2/6)*(‖lat k-c‖^2+2*eps) ≤ line A (lat k-c) t := by
    have hh := mul_le_mul_of_nonneg_right (big_bound ht)
      (show 0 ≤ J (lat k-c)+2*16384 by unfold J; positivity)
    unfold J at he hh
    unfold eps
    linarith only [he,hh]
  have h₂ : 1 ≤ Real.sqrt (g t)*(1+t^2/6) := by
    have hn : 0 ≤ Real.sqrt (g t)*(1+t^2/6) := by positivity
    have hq : 1 ≤ (Real.sqrt (g t)*(1+t^2/6))^2 := by
      rw [mul_pow,Real.sq_sqrt (g_pos t).le]
      unfold g
      field_simp
      nlinarith only [sq_nonneg (t^2)]
    nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg (g t)),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ‖lat k-c‖^2+2*eps by have := eps_pos; positivity)]

lemma skip_zero (hf : Frame u c j) (ht : t ∈ Set.Icc (tval a) (tval b))
    (he : (6*D^2+big a b)*u.hi ≤ 6*D^2*outside u a b) :
    Cut A c eps t (g t) (g t) := by
  apply skip_of_scaled (k := 0) ht
  rw [lat_zero,line_zero,show J (0-c) = J c by simp [J]]
  have he' : (6*16384^2+(big a b:ℝ))*(u.hi:ℝ) ≤
      6*16384^2*(outside u a b:ℝ) := by unfold D at he; exact_mod_cast he
  have := big_nn a b
  linarith only [(hf.cent ht).1, mul_le_mul_of_nonneg_left hf.hi
    (show 0 ≤ 6*16384^2+(big a b:ℝ) by positivity),
    mul_le_mul_of_nonneg_left he' (show 0 ≤ j by linarith [hf.pos])]

lemma skip_ax (hf : Frame u c j) (ht : t ∈ Set.Icc (tval a) (tval b))
    (he : (6*D^2+big a b)*up u ≤ 6*D^2*nearMin u a b) :
    Cut A c eps t (g t) (g t) := by
  obtain ⟨k,hk⟩ := ax_lat aa
  apply skip_of_scaled (k := k) ht
  rw [hk,line_ax,sq_ax]
  have he' : (6*16384^2+(big a b:ℝ))*(4*16384^4+2*16384^2*(u.xmax:ℝ)+u.high) ≤
      6*16384^2*(nearMin u a b:ℝ) := by unfold up D at he; exact_mod_cast he
  have := big_nn a b
  unfold proj
  linarith only [he',(side_span hf ht).1,mul_le_mul_of_nonneg_left hf.high
    (show 0 ≤ 6*16384^2+(big a b:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hf.xmax (show 0 ≤ 6*16384^2+2*(big a b:ℝ) by positivity)]

end Inaba13.Cone
