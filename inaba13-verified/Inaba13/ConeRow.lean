import Inaba13.ConePanels

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000


variable {a z : ℤ} {j : ℝ} {u : Profile} {c n : ℂ}

lemma scan_sound (hf : Frame u c j) (hc : 1/128 ≤ ‖c‖) (l : List Panel)
    (ha : -D ≤ a) (h : scan u l a z = true) :
    (∫ t in tval a..1, slice A c eps t) ≤ -(z:ℝ)/(16384*1000000) := by
  induction l generalizing a z with
  | nil =>
    simp only [scan,List.foldr_nil,decide_eq_true_eq] at h
    obtain ⟨rfl,hz⟩ := h
    have hz' : (z:ℝ) ≤ 0 := by exact_mod_cast hz
    rw [show tval D = 1 by norm_num [tval,D],intervalIntegral.integral_same]
    linarith
  | cons p l ih =>
    change (decide (a ≤ p.b ∧ p.b ≤ D ∧ accepted u a p.b p.k p.m p.w) &&
        scan u l p.b (z+(p.b-a)*p.w)) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hab,hb,hp⟩,hh⟩ := h
    have h₁ := panel hf hc ha hab hb hp
    have h₂ := ih (ha.trans hab) hh
    have hi := limits ha hab hb
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (slice_between A c eps hi.left hi.ord hi.right)
      (slice_between A c eps (hi.left.trans hi.ord) hi.right le_rfl)]
    unfold Paid weight tval at h₁
    unfold tval at h₂ ⊢
    push_cast at h₂
    linarith only [h₁,h₂]

lemma row_sound (hf : Frame u c j) (hc : 1/128 ≤ ‖c‖) {l : List Panel}
    (h : row u l z = true) :
    (∫ t in Set.Icc (-1:ℝ) 1, slice A c eps t) ≤ (z:ℝ)/(16384*1000000) := by
  have he := scan_sound hf hc l le_rfl (show scan u l (-D) (-z) = true from h)
  rw [show tval (-D) = -1 by norm_num [tval,D],Int.cast_neg,neg_neg] at he
  rwa [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]

lemma act_B : Sym (fun x => B*x) := by
  have he : rot (1/6) = B := by
    have h : 2*Real.pi*(1/6) = Real.pi/3 := by ring
    apply Complex.ext <;> simp only [rot,h,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_three,Real.cos_pi_div_three,B]
  rw [← he]
  exact sixth

lemma act_next {m : ℂ} (h : Sym (fun x => n*x)) (he : B*n = m) : Sym (fun x => m*x) := by
  subst m
  simp_rw [mul_assoc]
  refine ⟨act_B.surj.comp h.surj,?_,?_,?_,?_,?_⟩
  · intro x y; rw [mul_add,mul_add]
  · intro x; exact (act_B.norm _).trans (h.norm _)
  · intro x; exact (congrArg (B*·) (h.rad x)).trans (act_B.rad _)
  · intro k
    obtain ⟨l,hl⟩ := h.into k
    obtain ⟨p,hp⟩ := act_B.into l
    exact ⟨p,(congrArg (B*·) hl).trans hp⟩
  · intro k
    obtain ⟨l,hl⟩ := act_B.onto k
    obtain ⟨p,hp⟩ := h.onto l
    exact ⟨p,(congrArg (B*·) hp).trans hl⟩

lemma axis_act (hn : Axis n) : Sym (fun x => n*x) := by
  have hC : Sym (fun x => C*x) :=
    act_next act_B (by apply Complex.ext <;> simp [B,C] <;> nlinarith [rt])
  have ha : Sym (fun x => (-A)*x) :=
    act_next hC (by apply Complex.ext <;> simp [A,B,C] <;> nlinarith [rt])
  have hb : Sym (fun x => (-B)*x) :=
    act_next ha (by rw [show A = 1 by rfl,mul_neg,mul_one])
  have hc : Sym (fun x => (-C)*x) :=
    act_next hb (by rw [mul_neg]; congr 1; apply Complex.ext <;> simp [B,C] <;> nlinarith [rt])
  have hA : Sym (fun x => A*x) :=
    act_next hc (by apply Complex.ext <;> simp [A,B,C] <;> nlinarith [rt])
  have hB := act_B
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

def localC (n c : ℂ) : ℂ := ⟨U n c,V n c⟩
lemma local_eq (hn : Axis n) (c : ℂ) : n*localC n c = c := xy_proj hn.unit c
lemma local_norm (hn : Axis n) (c : ℂ) : ‖localC n c‖ = ‖c‖ := by
  simpa [norm_mul,hn.unit] using congrArg norm (local_eq hn c)

lemma rotate_slice (hn : Axis n) (c : ℂ) (δ t : ℝ) :
    slice n c δ t = slice A (localC n c) δ t := by
  have he (x : ℝ) : ray n c δ x t = ray A (localC n c) δ x t := by
    simp only [ray,localCost,xy,show A = 1 by rfl,one_mul]
    have h := (axis_act hn).value (⟨x,x/Real.sqrt 3*t⟩ : ℂ) (localC n c) δ
    rw [local_eq hn] at h
    rw [h]
  unfold slice
  simp_rw [he]

end Inaba13.Cone
