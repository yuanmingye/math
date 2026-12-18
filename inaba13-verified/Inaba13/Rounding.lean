import Inaba13.Certificate

/-! Interface for verification of an individual row at rounded grid centres.
The crucial point is that rounding may change an indicator abruptly. Enlarge
the tests in the integrand before integrating. -/
noncomputable section
namespace Inaba13
open MeasureTheory Finset
open scoped Classical

lemma envelope_mono {x c d : ℂ} {δ ε : ℝ} (h : ‖c-d‖ + δ ≤ ε) :
    envelope x c δ ≤ envelope x d ε := by
  have h1 : gap (x+c) ≤ gap x + δ → gap (x+d) ≤ gap x+ε := by
    intro hc
    have hh : gap (x+d) ≤ gap (x+c) + dist (x+d) (x+c) := Metric.infDist_le_infDist_add_dist
    rw [dist_add_left,dist_comm,dist_eq_norm] at hh
    linarith
  have h2 : nearBlock x c δ → nearBlock x d ε := by
    rintro ⟨k,hk,hb⟩
    refine ⟨k,hk,?_⟩
    let e := radial (x-lat k)
    have hh : gap (e+c) ≤ gap (e+d)+dist (e+c) (e+d) := Metric.infDist_le_infDist_add_dist
    rw [dist_add_left,dist_eq_norm] at hh
    change 1 ≤ gap (e+d)+ε
    change 1 ≤ gap (e+c)+δ at hb
    linarith
  unfold envelope
  split_ifs <;> first | norm_num <;> tauto

lemma chart_norm_sq (x y : ℝ) : ‖chart x y‖^2 = 4*(x^2+x*y+y^2) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [chart]
  nlinarith only [congrArg (fun a => a*y^2) (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

lemma grid_error {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    ‖chart x y‖ ≤ 3.47*B := by
  have h : 0 ≤ B := (abs_nonneg x).trans hx
  have h1 : x^2 ≤ B^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have h2 : y^2 ≤ B^2 := by nlinarith [sq_abs y,abs_nonneg y]
  nlinarith [chart_norm_sq x y,sq_nonneg (x-y),sq_nonneg B,norm_nonneg (chart x y)]

def snap (L : ℕ) (k : ℤ × ℤ) : ℂ := chart ((k.1:ℝ)/L) ((k.2:ℝ)/L)
def tolerance (L : ℕ) : ℝ := 321/(128*(L:ℝ))

/-- The rounding condition to check for each sample, in lattice coordinates. -/
def Snaps (L : ℕ) (c : ℂ) (k : ℤ × ℤ) : Prop :=
  ∃ a b : ℝ, c = chart a b ∧ |a*L-(k.1:ℝ)| ≤ 0.501 ∧ |b*L-(k.2:ℝ)| ≤ 0.501

lemma rounding_slack {L : ℕ} (hL : 0 < L) {c : ℂ} {k : ℤ × ℤ} (h : Snaps L c k) :
    ‖c-snap L k‖ + radiusErr L ≤ tolerance L := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have aux (x y : ℝ) (hs : |x*L-y| ≤ 0.501) : |x-y/L| ≤ 0.501/(L:ℝ) := by
    rw [show x-y/L = (x*L-y)/L by field_simp,abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right hs hl.le
  have he : chart a b - snap L k = chart (a-k.1/(L:ℝ)) (b-k.2/(L:ℝ)) := by
    rw [sub_eq_iff_eq_add]
    unfold snap
    rw [← chart_add,sub_add_cancel,sub_add_cancel]
  rw [he]
  apply (add_le_add_right (grid_error (aux _ _ ha) (aux _ _ hb)) (radiusErr L)).trans
  unfold radiusErr tolerance
  field_simp
  norm_num

lemma round_mean {L : ℕ} (hL : 0 < L) {c : ℂ} {k : ℤ × ℤ} (h : Snaps L c k) :
    envelopeMean c (radiusErr L) ≤ envelopeMean (snap L k) (tolerance L) :=
  integral_mono (envelope_integrable _ _) (envelope_integrable _ _)
    (fun _ => envelope_mono (rounding_slack hL h))

/-- Sufficient obligations for the integer program, using full-circle indices.
The executable uses symmetry to sum just one twelfth of those indices. -/
theorem certify_ring {L p Q m : ℕ} (hL : 0 < L)
    (locations : ℕ → ℕ → ℤ × ℤ) (weights : ℕ → ℕ → ℤ)
    (hs : ∀ q, p ≤ q → q < Q → ∀ i, i < 24*Q →
      Snaps L (polarMid L Q q i) (locations q i))
    (hi : ∀ q, p ≤ q → q < Q → ∀ i, i < 24*Q →
      envelopeMean (snap L (locations q i)) (tolerance L) ≤ (weights q i:ℝ)/10000000)
    (hw : ∀ q, p ≤ q → q < Q →
      (∑ i ∈ range (24*Q), weights q i) ≤ 24*(Q:ℤ)*(m:ℤ)) :
    RingBounds L p Q m := by
  intro q hp hq
  calc
    meshSum L Q q ≤ ∑ i ∈ range (24*Q), (weights q i:ℝ)/10000000 := by
      refine sum_le_sum fun i hit => ?_
      have him := mem_range.mp hit
      exact (round_mean hL (hs q hp hq i him)).trans (hi q hp hq i him)
    _ ≤ _ := by
      rw [← Finset.sum_div,← Int.cast_sum,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast hw q hp hq

/-- The geometric test behind the excluded arcs in the external check. -/
lemma exclude_margin {D d : ℝ} (hD : 0 < D) (hsmall : D ≤ 1/20)
    (hd : 0 ≤ d) (h : d^2 ≤ 1-2*D) : d < 1-D := by
  nlinarith [sq_pos_of_pos hD]

/-- A strict separation margin for the radial lower integral. -/
lemma radial_margin {D d s : ℝ} (hD : 0 < D) (hsmall : D ≤ 1/20)
    (hd : 0 ≤ d) (hs : s^2 ≤ 4/3) (h : s^2+12/5*D ≤ d^2) :
    s+D < d := by
  have hu : s ≤ 1.16 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hu hD.le,
    mul_le_mul_of_nonneg_right hsmall hD.le]

end Inaba13
