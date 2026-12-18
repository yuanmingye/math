import Inaba13.RayGeometry

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/-- The area of a radial strip parameterized by squared abscissas. -/
def band (a b : ℝ) := (Set.Ioc (Real.sqrt a) (Real.sqrt b)).indicator (fun x : ℝ => x)
def unitInterval := volume.restrict (Set.Icc (0:ℝ) 1)

lemma band_int (a b : ℝ) : Integrable (band a b) unitInterval :=
  (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).indicator measurableSet_Ioc

lemma band_eq {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    band a b x = if a < x^2 ∧ x^2 ≤ b then x else 0 := by
  have h₁ : Real.sqrt a < x ↔ a < x^2 := by
    constructor <;> intro <;> nlinarith [Real.sq_sqrt ha,Real.sqrt_nonneg a]
  have h₂ : x ≤ Real.sqrt b ↔ x^2 ≤ b := by
    constructor <;> intro <;> nlinarith [Real.sq_sqrt hb,Real.sqrt_nonneg b]
  simp only [band,Set.indicator_apply,Set.mem_Ioc,h₁,h₂]

lemma band_area {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x, band a b x ∂unitInterval) = (b-a)/2 := by
  have hs : Set.Ioc (Real.sqrt a) (Real.sqrt b) ⊆ Set.Icc (0:ℝ) 1 := by
    intro x hx
    exact ⟨(Real.sqrt_nonneg _).trans hx.1.le,
      hx.2.trans (by simpa using Real.sqrt_le_sqrt hb)⟩
  unfold band unitInterval
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr hs,
    ← intervalIntegral.integral_of_le (Real.sqrt_le_sqrt hab),integral_id,
    Real.sq_sqrt (ha.trans hab),Real.sq_sqrt ha]

/-- u is the end of the charged near interval. b is the end of the
guaranteed no-hit interval. Both refer to the square of x. -/
structure Cut (n c : ℂ) (δ t u b : ℝ) : Prop where
  lo : g t ≤ b
  hi : b ≤ 1
  mode : u = cap t ∨ (u = g t ∧ b = g t ∧ gap (unitPoint n t+c) + δ < 1)
  safe : ∀ x ∈ Set.Ioo (0:ℝ) 1, g t < x^2 → x^2 ≤ b →
      ‖point n t x‖ + δ < gap (point n t x+c)

def charge (t u b x : ℝ) :=
  x + 12*band (g t) u x - 11*band (g t) (min (cap t) b) x - band (g t) b x

def price (t u b : ℝ) :=
  (1 + 12*(u-g t) - 11*(min (cap t) b - g t) - (b-g t))/2

variable {n c : ℂ} {δ t x u b : ℝ}

lemma Cut.charge_int (h : Cut n c δ t u b) :
    Integrable (charge t u b) unitInterval ∧ (∫ x, charge t u b x ∂unitInterval) = price t u b := by
  have hc := g_cap t
  have hu : g t ≤ u ∧ u ≤ cap t := by
    rcases h.mode with rfl|⟨rfl,_,_⟩ <;> exact ⟨by linarith,by linarith⟩
  have hi : Integrable (fun x => x) unitInterval := continuous_id.integrableOn_Icc
  have he : (∫ x, x ∂unitInterval) = 1/2 := by
    unfold unitInterval
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),integral_id]
    norm_num
  have h₁ := (band_int (g t) u).const_mul (12:ℝ)
  have h₂ := (band_int (g t) (min (cap t) b)).const_mul (11:ℝ)
  have h₃ := band_int (g t) b
  refine ⟨((hi.add h₁).sub h₂).sub h₃,?_⟩
  unfold charge price
  erw [integral_sub ((hi.add h₁).sub h₂) h₃,integral_sub (hi.add h₁) h₂,
    integral_add hi h₁,integral_const_mul,integral_const_mul,he,
    band_area (g_pos t).le hu.1 (hu.2.trans (min_le_left ..)),
    band_area (g_pos t).le (le_min hc h.lo) ((min_le_right ..).trans h.hi),
    band_area (g_pos t).le h.lo h.hi]
  ring

lemma Cut.dominates (h : Cut n c δ t u b) (hn : Axis n) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hne : x^2 ≠ g t) :
    ray n c δ x t ≤ charge t u b x := by
  let z := point n t x
  have hg := g_pos t
  have hc := g_cap t
  have hl := h.lo
  have hu : g t ≤ u ∧ u ≤ cap t := by
    rcases h.mode with rfl|⟨rfl,_,_⟩ <;> exact ⟨by linarith,by linarith⟩
  have hsq : ‖z‖^2*g t = x^2 := point_sq hn.unit t x
  obtain ⟨hz,huniq⟩ := point_cell hn ht hx
  have hfar : 79/75 < gap z ^ 2 ↔ cap t < x^2 := by
    rw [show gap z = ‖z‖ from hz,← mul_lt_mul_iff_left₀ hg,hsq,cap,min_lt_iff]
    have ha : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    simp [ha.not_gt]
  change x*(envelope z c δ + 1) ≤ _
  unfold charge envelope
  rw [band_eq hg.le (hg.le.trans hu.1) hx.1.le,
    band_eq hg.le (hg.le.trans (le_min hc hl)) hx.1.le,band_eq hg.le (hg.le.trans hl) hx.1.le]
  simp only [le_min_iff,hfar]
  have hx' := hx.1
  by_cases h₀ : g t < x^2
  · have hmiss : x^2 ≤ b → ¬ gap (z+c) ≤ gap z+δ := by
      intro hb
      rw [show gap z = ‖z‖ from hz]
      exact (h.safe _ hx h₀ hb).not_ge
    rcases h.mode with rfl|⟨rfl,rfl,hbad⟩
    · by_cases h₁ : x^2 ≤ b
      · simp only [h₀,true_and,h₁,and_true,hmiss h₁,false_and,if_false,if_true]
        split_ifs <;> linarith
      · simp only [h₀,true_and,h₁,and_false,if_false]
        split_ifs <;> linarith
    · have hm : ¬ nearBlock z c δ := by
        rintro ⟨k,hk,ha⟩
        rw [huniq k hk,lat_zero,sub_zero,show radial z = unitPoint n t from point_rad t hx'] at ha
        linarith
      simp only [hm,and_false,if_false,not_le.mpr h₀,h₀]
      split_ifs <;> linarith
  · have hs : ¬ 1 ≤ gap z := by
      rw [show gap z = ‖z‖ from hz]
      intro hge
      have ht' := mul_le_mul_of_nonneg_right (show 1 ≤ ‖z‖^2 by nlinarith) hg.le
      exact hne (by linarith)
    simp only [hs,false_and,and_false,h₀,if_false]
    split_ifs <;> linarith

lemma Cut.slice_le (h : Cut n c δ t u b) (hn : Axis n) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    slice n c δ t ≤ price t u b := by
  have hi : Integrable (fun x => ray n c δ x t) unitInterval := by
    let p (x : ℝ) := (x,x/Real.sqrt 3*t)
    have hp : Measurable p := by unfold p; fun_prop
    unfold unitInterval
    apply Integrable.bdd_mul' (c := 1) (local_int hp n c δ) measurable_id.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (Real.norm_of_nonneg hx.1).trans_le hx.2
  obtain ⟨hj,he⟩ := h.charge_int
  have hmem : ∀ᵐ x ∂unitInterval, x ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hne (a : ℝ) : ∀ᵐ x ∂unitInterval, x ≠ a := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  rw [← he]
  apply integral_mono_ae hi hj
  filter_upwards [hmem,hne 0,hne 1,hne (Real.sqrt (g t))] with x hx h₀ h₁ hs
  apply h.dominates hn ht ⟨lt_of_le_of_ne hx.1 h₀.symm,lt_of_le_of_ne hx.2 h₁⟩
  intro heq
  exact hs (by rw [← heq,Real.sqrt_sq hx.1])

/-- A certificate may use different radial cuts on each angular interval.
All the outstanding integrations are now one-dimensional. -/
def Charges (c : ℂ) (δ bound : ℝ) : Prop :=
  ∃ F : ℂ → ℝ → ℝ,
    (∀ n ∈ axes, IntegrableOn (F n) (Set.Icc (-1:ℝ) 1)) ∧
    (∀ n ∈ axes, ∀ᵐ t ∂volume.restrict (Set.Icc (-1:ℝ) 1),
      ∃ u b, Cut n c δ t u b ∧ price t u b ≤ F n t) ∧
    (∑ n ∈ axes, ∫ t in Set.Icc (-1:ℝ) 1, F n t) ≤ 6*(1+bound)

theorem Charges.mean {bound : ℝ} (h : Charges c δ bound) :
    envelopeMean c δ ≤ bound := by
  obtain ⟨F,hi,hv,hs⟩ := h
  have he : total c δ ≤ 6*(1+bound) := by
    refine le_trans (sum_le_sum ?_) hs
    intro n hn
    apply integral_mono_ae (slice_int n c δ) (hi n hn)
    filter_upwards [hv n hn,ae_restrict_mem measurableSet_Icc] with t ht ht'
    obtain ⟨u,b,hb,he⟩ := ht
    exact (hb.slice_le (mem_axes.mp hn) ht').trans he
  linarith [mean_upper c δ]

theorem entry_of_charges {L p Q : ℕ} {w : ℤ × ℤ → ℤ}
    (h : ∀ k, Fixed.Wedge L k → Fixed.Used L p Q k →
      Charges (snap L k) (tolerance L) ((w k:ℝ)/10000000)) :
    Fixed.EntryBounds L p Q w :=
  fun k hk hu => (h k hk hu).mean

end Inaba13.Area
