import Inaba13.ConeSides

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000

lemma short_neighbor {k : ℤ × ℤ} (hk : k ≠ 0) (h : ‖lat k‖ < 2.7) :
    ∃ n, Axis n ∧ lat k = 2*n := by
  rcases k with ⟨m,n⟩
  have he : ‖lat (m,n)‖^2 = 4*((m:ℝ)^2 + (m:ℝ)*n + (n:ℝ)^2) := by
    rw [ns]; simp only [lat,chart]
    linear_combination (n:ℝ)^2 * rt
  have hu : ((m:ℝ)^2 + (m:ℝ)*n + (n:ℝ)^2) < 2 := by
    nlinarith [norm_nonneg (lat (m,n))]
  have hv : m^2 + m*n + n^2 < 2 := by exact_mod_cast hu
  have hs (a b : ℤ) (hi : a^2+a*b+b^2 < 2) : -1 ≤ a ∧ a ≤ 1 := by
    have ha : 3*a^2 < 8 := by nlinarith [sq_nonneg (a+2*b)]
    constructor <;> by_contra! h' <;> nlinarith
  obtain ⟨h1,h2⟩ := hs m n hv
  obtain ⟨h3,h4⟩ := hs n m (by linarith)
  interval_cases m <;> interval_cases n <;> norm_num at hv <;> norm_num at hk
  · exact ⟨-A,by simp [Axis],by apply Complex.ext <;> norm_num [A,lat,chart]⟩
  · exact ⟨C,by simp [Axis],by apply Complex.ext <;> norm_num [C,lat,chart]; ring⟩
  · exact ⟨-B,by simp [Axis],by apply Complex.ext <;> norm_num [B,lat,chart]; ring⟩
  · exact ⟨B,by simp [Axis],by apply Complex.ext <;> norm_num [B,lat,chart]; ring⟩
  · exact ⟨-C,by simp [Axis],by apply Complex.ext <;> norm_num [C,lat,chart]; ring⟩
  · exact ⟨A,by simp [Axis],by apply Complex.ext <;> norm_num [A,lat,chart]⟩


variable {a b m w : ℤ} {t j : ℝ} {u : Profile} {c : ℂ}

lemma weight_ge (hm : N ≤ m) : 1 ≤ weight m := by
  have h : (1000000:ℝ) ≤ m := by unfold N at hm; exact_mod_cast hm
  unfold weight; linarith

def Guard (v : ℂ) (m : ℤ) (t : ℝ) :=
  0 ≤ ‖v‖^2-12/5*eps ∧ line A v t ≤ weight m*(‖v‖^2-12/5*eps)

lemma guard_center (hf : Frame u c j) (hc : 1/128 ≤ ‖c‖)
    (ht : t ∈ Set.Icc (tval a) (tval b)) (hs : safe u a b m) :
    Guard (0-c) m t := by
  have hh : (inside u a b:ℝ) ≤ u.lo := by exact_mod_cast hs.2.1
  have h : 16384^4*line A (0-c) t ≤ J c - 3*16384 := by
    rw [line_zero]
    exact (hf.cent ht).2.trans ((mul_le_mul_of_nonneg_left hh (by linarith [hf.pos])).trans hf.lo)
  have hn : 0 ≤ ‖0-c‖^2-12/5*eps := by
    rw [zero_sub,norm_neg]
    unfold eps; nlinarith
  refine ⟨hn,le_trans ?_ (le_mul_of_one_le_left hn (weight_ge hs.1))⟩
  rw [show ‖0-c‖ = ‖c‖ by simp]
  unfold J at h
  unfold eps
  linarith only [h]

lemma guard_side (hf : Frame u c j) {n : ℂ} (hn : Axis n)
    (hm : N ≤ m) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (h : OK c n m t ∨ (n = -A ∨ n = -B ∨ n = C)) :
    Guard (2*n-c) m t := by
  have ht' := norm_add_le (2*n-c) c
  rw [sub_add_cancel,norm_mul,hn.unit,mul_one,Complex.norm_ofNat] at ht'
  have h₁ : 3 ≤ ‖2*n-c‖^2 - 12/5*eps := by
    unfold eps; nlinarith [hf.size]
  have hp := weight_ge hm
  refine ⟨by linarith,?_⟩
  rcases h with h|h
  · have hm' : 0 ≤ (m:ℝ) := by unfold weight at hp; linarith
    unfold OK J at h
    unfold weight eps
    linarith only [h,hm']
  · have h₂ : line A (2*n-c) t ≤ 3 := by
      have h₃ := (abs_le.mp ((Complex.abs_re_le_norm c).trans hf.size)).1
      have h₄ : -(1:ℝ)/16 ≤ c.im/Real.sqrt 3*t := by
        have h := ybound hf.size
        rcases le_total t 0 with h'|h'
        · nlinarith [h.2,ht.1]
        · nlinarith [h.1,ht.2]
      have he : line A (2*n-c) t =
          line A (2*n) t - 2*(c.re+c.im/Real.sqrt 3*t) := by
        simp [line,A,U,V]; ring
      have hs : line A (2*n) t ≤ 0 := by
        rcases h with rfl|rfl|rfl <;> norm_num [line,A,B,C,U,V] <;>
          field_simp <;> nlinarith [ht.1,ht.2,Real.sqrt_nonneg 3]
      linarith
    exact (h₂.trans h₁).trans (le_mul_of_one_le_left (by linarith) hp)

lemma safe_cut (hf : Frame u c j) (hc : 1/128 ≤ ‖c‖)
    (ha : -D ≤ a) (hb : b ≤ D) (ht : t ∈ Set.Icc (tval a) (tval b))
    (hs : safe u a b m) :
    Cut A c eps t (Area.cap t) (max (g t) ((weight m)⁻¹^2)) := by
  have ht' : t ∈ Set.Icc (-1:ℝ) 1 := by
    have hr := t_range ht
    have hab : a ≤ b := by exact_mod_cast hr.1.trans hr.2
    exact (limits ha hab hb).mem ht
  apply lower aa ht' (by linarith [hf.size]) eps_pos eps_small (weight_ge hs.1)
  intro k hk
  right
  by_cases he : k = 0
  · rw [he,lat_zero]
    exact guard_center hf hc ht hs
  have hd := (mem_filter.mp hk).2
  have ht'' := norm_add_le (lat k-c) c
  rw [sub_add_cancel] at ht''
  obtain ⟨n,hn,he'⟩ := short_neighbor he (by linarith [hf.size])
  rw [he']
  apply guard_side hf hn hs.1 ht'
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (ok_ax hf ht hs)
  · exact Or.inl (ok_pos hf ht hb hs)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl (ok_neg hf ht ha hs)

lemma panel {k : ℕ} (hf : Frame u c j) (hc : 1/128 ≤ ‖c‖)
    (ha : -D ≤ a) (hab : a ≤ b) (hb : b ≤ D) (h : accepted u a b k m w) :
    Paid c eps (tval a) (tval b) (weight w) := by
  have h₁ (he : 2*w = N) : weight w = 1/2 := by
    have h : 2*(w:ℝ) = 1000000 := by unfold N at he; exact_mod_cast he
    unfold weight
    linarith
  have hi := limits ha hab hb
  unfold accepted at h
  split at h
  · rw [h₁ h.1]
    exact paid_exclude hi (fun _ ht => skip_zero hf ht h.2)
  split at h
  · rw [h₁ h.1]
    exact paid_exclude hi (fun _ ht => skip_ax hf ht h.2)
  split at h
  · exact paid_basic hi (fun _ ht => basic_ok h ht)
  exact paid_safe hi (rate_ok h.1.1 h.2) (fun _ ht => safe_cut hf hc ha hb ht h.1)

end Inaba13.Cone
