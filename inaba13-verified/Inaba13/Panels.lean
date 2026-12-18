import Inaba13.Primitive

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

def quad (A B C t : ℝ) := A*t^2 + 2*B*t + C

/-- Endpoints plus an exact vertex test. No floating-point roots. -/
def nonnegative (a b A B C : ℝ) :=
  0 ≤ quad A B C a ∧ 0 ≤ quad A B C b ∧
    (A ≤ 0 ∨ 0 ≤ A*a+B ∨ A*b+B ≤ 0 ∨ B^2 ≤ A*C)

lemma quad_sound {a b A B C t : ℝ} (h : nonnegative a b A B C) (ht : t ∈ Set.Icc a b) :
    0 ≤ quad A B C t := by
  obtain ⟨ha,hb,hh⟩ := h
  unfold quad at *
  obtain ⟨hl,hr⟩ := ht
  by_cases hn : A ≤ 0
  · rcases le_total 0 (A*t+B) with hx|hx
    · nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hl) hx,
        mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (t-a))]
    · nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hr) (neg_nonneg.mpr hx),
        mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (t-b))]
  have hp := lt_of_not_ge hn
  rcases hh.resolve_left hn with hx|hx|hx
  · nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hl) hx,
      mul_nonneg hp.le (sq_nonneg (t-a))]
  · nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hr) (neg_nonneg.mpr hx),
      mul_nonneg hp.le (sq_nonneg (t-b))]
  · apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [hx,sq_nonneg (A*t+B)]

def checkSq (a b p q K H : ℝ) :=
  nonnegative a b (K*q^2-H/3) (K*p*q) (K*p^2-H)

lemma checkSq_sound {a b p q K H t : ℝ} (h : checkSq a b p q K H)
    (ht : t ∈ Set.Icc a b) :
    H ≤ g t * (K * (affine p q t)^2) := by
  have he := quad_sound h ht
  unfold quad at he
  unfold g affine
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [he]

def denom (w : ℂ) (δ : ℝ) := ‖w‖^2-12/5*δ

/-- For each retained copy these are tests at two endpoints. -/
def below (n c : ℂ) (δ a b p q : ℝ) : Prop :=
  ∀ k ∈ copies c,
    let w := lat k-c
    (line n w a ≤ -4*δ ∧ line n w b ≤ -4*δ) ∨
    (0 ≤ denom w δ ∧ line n w a ≤ affine p q a * denom w δ ∧
      line n w b ≤ affine p q b * denom w δ)

variable {n c : ℂ} {a b p q t δ : ℝ}

lemma line_le {w : ℂ} {d : ℝ} (hl : line n w a ≤ affine p q a * d)
    (hr : line n w b ≤ affine p q b * d) (ht : t ∈ Set.Icc a b) :
    line n w t ≤ affine p q t*d := by
  have he (s : ℝ) : line n w s ≤ affine p q s*d ↔
      affine (2*U n w-p*d) (2*V n w/Real.sqrt 3-q*d) s ≤ 0 := by
    simp only [line,affine,div_eq_mul_inv]; constructor <;> intro h <;> linarith
  exact (he t).mpr (affine_le ((he a).mp hl) ((he b).mp hr) ht)

lemma below_cut (hn : Axis n) (hc : ‖c‖ ≤ 1.2) (hδ : 0 < δ) (hd : δ ≤ 1/20)
    (hl : 1 ≤ affine p q a) (hr : 1 ≤ affine p q b)
    (hv : below n c δ a b p q) (ht : t ∈ Set.Icc a b) (ht' : t ∈ Set.Icc (-1:ℝ) 1) :
    Cut n c δ t (cap t) (max (g t) (((affine p q t)⁻¹)^2)) := by
  apply lower hn ht' hc hδ hd (affine_one hl hr ht)
  intro k hk
  rcases hv k hk with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩
  · left
    have he := line_le (p := -4*δ) (q := 0) (d := 1) (n := n) (w := lat k-c)
      (by simpa [affine] using h₁) (by simpa [affine] using h₂) ht
    simpa [affine] using he
  · exact Or.inr ⟨h₁,line_le h₂ h₃ ht⟩

def skip (n w : ℂ) (δ a b : ℝ) : Prop :=
  0 ≤ line n w a ∧ 0 ≤ line n w b ∧
  checkSq a b (2*U n w) (2*V n w/Real.sqrt 3) 1 ((‖w‖^2+2*δ)^2)

lemma skip_cut (hn : Axis n) (hδ : 0 < δ) (hd : δ ≤ 1/20)
    {k} (hs : skip n (lat k-c) δ a b) (ht : t ∈ Set.Icc a b) :
    Cut n c δ t (g t) (g t) := by
  obtain ⟨h₁,h₂,h₃⟩ := hs
  apply excluded hn hδ hd (k := k)
  let w := lat k-c
  have hl : 0 ≤ line n w t := by
    change 0 ≤ line n w a at h₁
    change 0 ≤ line n w b at h₂
    unfold line at *
    rcases le_total 0 (V n w/Real.sqrt 3) with h|h
    · linarith [mul_le_mul_of_nonneg_left ht.1 h]
    · linarith [mul_le_mul_of_nonpos_left ht.2 h]
  have hm := checkSq_sound h₃ ht
  rw [one_mul,show affine (2*U n (lat k-c)) (2*V n (lat k-c)/Real.sqrt 3) t =
        line n w t by unfold w line affine; ring] at hm
  have hq : (Real.sqrt (g t)*line n w t)^2 = g t * line n w t ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (g_pos t).le]
  nlinarith only [hm,hq,mul_nonneg (Real.sqrt_nonneg (g t)) hl]

def capChoice (α β : ℝ) := (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 79/75)

lemma capChoice.le {α β} (h : capChoice α β) (t : ℝ) : cap t ≤ α + β*g t := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [cap]
  · simp [cap]

def factor (a b p q r : ℝ) :=
  (r = 6 ∧ checkSq a b p q (79/75) 1) ∨
  (r = 1/2 ∧ checkSq a b p q (-(79/75)) (-1))

lemma price_le {α β r : ℝ} (hcap : capChoice α β)
    (hl : 1 ≤ affine p q a) (hr : 1 ≤ affine p q b)
    (h : factor a b p q r) (ht : t ∈ Set.Icc a b) :
    price t (cap t) (max (g t) (((affine p q t)⁻¹)^2)) ≤
      panel p q (1/2+r*α) (r*β) (-r) t := by
  let M := affine p q t
  let w := M⁻¹ ^ 2
  have hm : 1 ≤ M := affine_one hl hr ht
  have hp : 0 < M := by linarith
  have hw : w*M^2 = 1 := by unfold w; field_simp
  have h₁ : w ≤ 1 := pow_le_one₀ (by positivity) ((inv_le_one₀ hp).mpr hm)
  have h₂ := le_max_right (g t) w
  have h₃ := hcap.le t
  change price t (cap t) (max (g t) w) ≤ 1/2+r*α + r*β*g t + -r*w
  unfold price
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · have he := checkSq_sound h ht
    change 1 ≤ g t * (79/75 * M^2) at he
    have h₄ : w ≤ 79/75*g t := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
      linarith
    have h₅ : w ≤ min (cap t) (max (g t) w) := le_min (le_min h₁ h₄) h₂
    linarith
  · have he := checkSq_sound h ht
    change -1 ≤ g t * (-(79/75) * M^2) at he
    have h₄ : 79/75*g t ≤ w := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
      linarith
    rw [min_eq_left (show cap t ≤ max (g t) w from (min_le_right ..).trans (h₄.trans h₂))]
    linarith

end Inaba13.Area
