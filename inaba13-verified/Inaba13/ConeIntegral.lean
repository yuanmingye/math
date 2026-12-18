import Inaba13.Window

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/-- The tangent to 3/(3+t²) majorizes it throughout the sector. -/
lemma tangent {m t : ℝ} (hm : m ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    g t ≤ g m + (-6*m/(3+m^2)^2)*(t-m) := by
  have h : 0 ≤ 3 - m^2 - 2*t*m := by nlinarith [hm.1,hm.2,ht.1,ht.2,sq_nonneg (t-m)]
  unfold g
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (t-m)) h]

lemma mid_int {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, g x) ≤ (b-a)*g ((a+b)/2) := by
  let m := (a+b)/2
  let d := -6*m/(3+m^2)^2
  have hm : m ∈ Set.Icc (-1:ℝ) 1 := by unfold m; constructor <;> linarith
  have he : (∫ t in a..b, g m + d*(t-m)) = (b-a)*g m := by
    have hi : IntervalIntegrable (fun t => t-m) volume a b :=
      (show Continuous (fun t => t-m) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul d),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun t => t) (continuous_id.intervalIntegrable _ _)
        intervalIntegrable_const,intervalIntegral.integral_const,integral_id]
    simp only [smul_eq_mul,m]
    ring
  rw [← he]
  exact intervalIntegral.integral_mono_on hab (g_cont.intervalIntegrable _ _)
    ((show Continuous (fun t => g m+d*(t-m)) by fun_prop).intervalIntegrable _ _)
    (fun _ ht => tangent hm (Set.Icc_subset_Icc ha hb ht))

/-- An interval can be charged at a fixed rate, including its baseline.
This form keeps all comparisons in the arithmetic certificate rational. -/
def Paid (c : ℂ) (δ a b W : ℝ) :=
  (∫ t in a..b, slice A c δ t) ≤ (b-a)*W

structure Interval (a b : ℝ) : Prop where
  left : -1 ≤ a
  ord : a ≤ b
  right : b ≤ 1

variable {c : ℂ} {δ a b W M : ℝ}

lemma Interval.mem (h : Interval a b) {t} (ht : t ∈ Set.Icc a b) :
    t ∈ Set.Icc (-1:ℝ) 1 := Set.Icc_subset_Icc h.left h.right ht

lemma Paid.of_bound (h : Interval a b) (hv : ∀ t ∈ Set.Icc a b, slice A c δ t ≤ W) :
    Paid c δ a b W := by
  have hi := slice_between A c δ h.left h.ord h.right
  unfold Paid
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on h.ord hi intervalIntegrable_const hv

lemma paid_basic (h : Interval a b)
    (hv : ∀ t ∈ Set.Icc a b, 1/2 + 6*(Area.cap t-g t) ≤ W) : Paid c δ a b W := by
  apply Paid.of_bound h
  intro t ht
  have hk : Cut A c δ t (Area.cap t) (g t) :=
    ⟨le_rfl,g_le t,Or.inl rfl,fun _ _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
  refine (hk.slice_le (Or.inl rfl) (h.mem ht)).trans ?_
  unfold price
  rw [min_eq_right (g_cap t)]
  linarith [hv _ ht]

lemma paid_exclude (h : Interval a b) (hv : ∀ t ∈ Set.Icc a b, Cut A c δ t (g t) (g t)) :
    Paid c δ a b (1/2) := by
  apply Paid.of_bound h
  intro t ht
  apply ((hv _ ht).slice_le (Or.inl rfl) (h.mem ht)).trans
  unfold price
  rw [min_eq_right (g_cap t)]
  linarith

lemma paid_linear (h : Interval a b) {q u : ℝ} (hq : 0 ≤ q)
    (hW : u+q*g ((a+b)/2) ≤ W)
    (hv : ∀ t ∈ Set.Icc a b, slice A c δ t ≤ u+q*g t) : Paid c δ a b W := by
  have hi := slice_between A c δ h.left h.ord h.right
  have hg := g_cont.intervalIntegrable a b (μ := volume)
  unfold Paid
  apply (intervalIntegral.integral_mono_on h.ord hi
    (IntervalIntegrable.add intervalIntegrable_const (hg.const_mul q)) hv).trans
  erw [intervalIntegral.integral_add intervalIntegrable_const (hg.const_mul q),
    intervalIntegral.integral_const_mul q g,intervalIntegral.integral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr h.ord),
    mul_le_mul_of_nonneg_left (mid_int h.left h.ord h.right) hq]

def ValidRate (a b R W : ℝ) :=
  (1/2 + 6*(1-R) ≤ W ∧ R ≤ 1 ∧ ∀ t ∈ Set.Icc a b, R ≤ 79/75*g t) ∨
  (1/2 + 6*(79/75*g ((a+b)/2)-R) ≤ W ∧ R ≤ 1 ∧ ∀ t ∈ Set.Icc a b, R ≤ 79/75*g t) ∨
  (1/2 + 1/2*(79/75*g ((a+b)/2)-R) ≤ W ∧ ∀ t ∈ Set.Icc a b, 79/75*g t ≤ R) ∨
  (∀ t ∈ Set.Icc a b, 1/2+6*(Area.cap t - R) ≤ W ∧ 1/2+1/2*(Area.cap t - R) ≤ W)

lemma paid_safe (h : Interval a b) {R : ℝ} (hr : ValidRate a b R W)
    (hv : ∀ t ∈ Set.Icc a b, Cut A c δ t (Area.cap t) (max (g t) R)) :
    Paid c δ a b W := by
  have hl (t) (ht : t ∈ Set.Icc a b) :
      slice A c δ t ≤ price t (Area.cap t) (max (g t) R) :=
    (hv _ ht).slice_le (Or.inl rfl) (h.mem ht)
  have high (t) (ht : t ∈ Set.Icc a b) (hc : R ≤ Area.cap t) :
      slice A c δ t ≤ 1/2+6*(Area.cap t-R) := by
    apply (hl t ht).trans
    unfold price
    linarith only [le_min hc (le_max_right (g t) R),le_max_right (g t) R]
  have low (t) (ht : t ∈ Set.Icc a b) (hc : Area.cap t ≤ R) :
      slice A c δ t ≤ 1/2+1/2*(Area.cap t-R) := by
    apply (hl t ht).trans
    unfold price
    rw [min_eq_left (hc.trans (le_max_right ..))]
    linarith only [le_max_right (g t) R]
  rcases hr with ⟨hw,h₁,h₂⟩|⟨hw,h₁,h₂⟩|⟨hw,h₂⟩|hw
  · apply Paid.of_bound h
    intro t ht
    linarith only [hw,high t ht (le_min h₁ (h₂ t ht)),show Area.cap t ≤ 1 from min_le_left ..]
  · apply paid_linear h (u := 1/2-6*R) (q := 6*(79/75)) (by norm_num) (by linarith)
    intro t ht
    linarith only [high t ht (le_min h₁ (h₂ t ht)),
      show Area.cap t ≤ 79/75*g t from min_le_right ..]
  · apply paid_linear h (u := 1/2-1/2*R) (q := 1/2*(79/75)) (by norm_num) (by linarith)
    intro t ht
    have hm : Area.cap t ≤ 79/75*g t := min_le_right ..
    linarith only [low t ht (hm.trans (h₂ t ht)),hm]
  · apply Paid.of_bound h
    intro t ht
    rcases le_total R (Area.cap t) with h'|h'
    · exact (high t ht h').trans (hw t ht).1
    · exact (low t ht h').trans (hw t ht).2

end Inaba13.Cone
