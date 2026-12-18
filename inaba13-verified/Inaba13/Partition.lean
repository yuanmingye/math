import Inaba13.Panels

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/-- A finite partition proof for a fixed grid entry and normal.
Each leaf uses endpoint inequalities and, if needed, a quadratic test. -/
inductive Parts (n c : ℂ) (δ : ℝ) : ℝ → ℝ → ℝ → Prop
  | middle : Parts n c δ (-1/8) (1/8) (17/128)
  | basic {a b α β : ℝ} (hc : capChoice α β) :
      Parts n c δ a b (panelBound 1 0 (1/2+6*α) (6*β-6) 0 a b)
  | exclude {a b : ℝ} {k : ℤ × ℤ} (hs : skip n (lat k-c) δ a b) :
      Parts n c δ a b ((b-a)/2)
  | direct {a b p q α β r : ℝ} (hc : capChoice α β)
      (hl : 1 ≤ affine p q a) (hr : 1 ≤ affine p q b)
      (h : factor a b p q r) (hv : below n c δ a b p q) :
      Parts n c δ a b (panelBound p q (1/2+r*α) (r*β) (-r) a b)
  | join {a b s u v : ℝ} (hs : s ∈ Set.Icc a b)
      (hl : Parts n c δ a s u) (hr : Parts n c δ s b v) : Parts n c δ a b (u+v)
  | relax {a b u v : ℝ} (h : Parts n c δ a b u) (hu : u ≤ v) : Parts n c δ a b v

theorem Parts.sound {n c : ℂ} {δ a b u : ℝ} (h : Parts n c δ a b u)
    (hn : Axis n) (hc : ‖c‖ ≤ 1.2) (hδ : 0 < δ) (hd : δ ≤ 1/20)
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in a..b, slice n c δ t) ≤ u := by
  induction h with
  | middle =>
    have hi := slice_between n c δ ha hab hb
    have hh : (∫ _ in (-1/8:ℝ)..(1/8), (17/32:ℝ)) = 17/128 := by
      rw [intervalIntegral.integral_const,smul_eq_mul]; norm_num
    rw [← hh]
    apply intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    intro t ht
    have hk : Cut n c δ t (cap t) (g t) :=
      ⟨le_rfl,g_le t,Or.inl rfl,fun _ _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
    apply (hk.slice_le hn (Set.Icc_subset_Icc ha hb ht)).trans
    have hg : 191/192 ≤ g t := by
      unfold g; rw [le_div_iff₀ (by positivity)]; nlinarith [ht.1,ht.2]
    unfold price
    rw [min_eq_right (g_cap t)]
    linarith [show cap t ≤ 1 from min_le_left ..]
  | @basic a b α β hcap =>
    apply panel_le ha hab hb (by simp [affine]) (by simp [affine])
    intro t ht
    have hk : Cut n c δ t (cap t) (g t) :=
      ⟨le_rfl,g_le t,Or.inl rfl,fun _ _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
    apply (hk.slice_le hn (Set.Icc_subset_Icc ha hb ht)).trans
    unfold price panel
    rw [min_eq_right (g_cap t),zero_mul]
    linarith [hcap.le t]
  | @exclude a b k hs =>
    have hi := slice_between n c δ ha hab hb
    have hh : (∫ _ in a..b, (1/2:ℝ)) = (b-a)/2 := by
      rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    rw [← hh]
    apply intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    intro t ht
    apply ((skip_cut hn hδ hd hs ht).slice_le hn (Set.Icc_subset_Icc ha hb ht)).trans
    unfold price
    rw [min_eq_right (g_cap t)]
    linarith
  | direct hcap hl hr hf hv =>
    apply panel_le ha hab hb hl hr
    intro t ht
    have ht' := Set.Icc_subset_Icc ha hb ht
    exact ((below_cut hn hc hδ hd hl hr hv ht ht').slice_le hn ht').trans
      (price_le hcap hl hr hf ht)
  | join hs _ _ ihl ihr =>
    have hs₀ := ha.trans hs.1
    have hs₁ := hs.2.trans hb
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (slice_between n c δ ha hs.1 hs₁) (slice_between n c δ hs₀ hs.2 hb)]
    exact add_le_add (ihl ha hs.1 hs₁) (ihr hs₀ hs.2 hb)
  | relax _ hu ih => exact (ih ha hab hb).trans hu

def Cell (c : ℂ) (δ R : ℝ) : Prop :=
  ∃ v : ℂ → ℝ, (∀ n ∈ axes, Parts n c δ (-1) 1 (v n)) ∧
    (∑ n ∈ axes, v n) ≤ 6*(1+R)

theorem Cell.bound {c : ℂ} {δ R : ℝ} (h : Cell c δ R)
    (hc : ‖c‖ ≤ 1.2) (hδ : 0 < δ) (hd : δ ≤ 1/20) : envelopeMean c δ ≤ R := by
  obtain ⟨v,hv,hu⟩ := h
  have he : total c δ ≤ 6*(1+R) := by
    refine le_trans (sum_le_sum ?_) hu
    intro n hn
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
    exact (hv n hn).sound (mem_axes.mp hn) hc hδ hd le_rfl (by norm_num) le_rfl
  linarith [mean_upper c δ]

end Inaba13.Area
