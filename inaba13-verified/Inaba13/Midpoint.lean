import Inaba13.Partition

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/- A family of grid cells controlled by a concrete angular certificate. -/
lemma skip_of {n w : ℂ} {p q d a b : ℝ}
    (hs : ‖w‖^2 = d) (hu : 2*U n w = p) (hv : 2*V n w = q*Real.sqrt 3)
    (h : 0 ≤ p+q*a ∧ 0 ≤ p+q*b ∧ checkSq a b p q 1 ((d+2*(1/20))^2)) :
    skip n w (1/20) a b := by
  have he : 2*V n w/Real.sqrt 3 = q := by
    rw [hv,mul_div_cancel_right₀ _ (by positivity)]
  have hl (t) : line n w t = p+q*t := by
    rw [← hu,← he]
    unfold line
    ring
  unfold skip
  rw [hl,hl,hu,he,hs]
  exact h

set_option maxHeartbeats 1000000 in
lemma outer_arcs {n : ℂ} (hn : Axis n) :
    (∃ k, skip n (lat k-A) (1/20) (-1) (-1/8)) ∧
    (∃ k, skip n (lat k-A) (1/20) (1/8) 1) := by
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor
  · refine ⟨(1,0),?_⟩
    apply skip_of (p := 2) (q := 0) (d := 1)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A]
    · norm_num [lat,chart,V,A]
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(1,0),?_⟩
    apply skip_of (p := 2) (q := 0) (d := 1)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A]
    · norm_num [lat,chart,V,A]
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(1,0),?_⟩
    apply skip_of (p := 1) (q := -1) (d := 1)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A,B]
    · norm_num [lat,chart,V,A,B]; ring
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(0,1),?_⟩
    apply skip_of (p := 3) (q := 1) (d := 3)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A,B]; nlinarith [rt]
    · norm_num [lat,chart,V,A,B]; ring
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(0,1),?_⟩
    apply skip_of (p := 3) (q := -1) (d := 3)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A,C]; nlinarith [rt]
    · norm_num [lat,chart,V,A,C]; ring
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(0,0),?_⟩
    apply skip_of (p := 1) (q := 1) (d := 1)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A,C]
    · norm_num [lat,chart,V,A,C]; ring
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(0,0),?_⟩
    apply skip_of (p := 2) (q := 0) (d := 1)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A]
    · norm_num [lat,chart,V,A]
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(0,0),?_⟩
    apply skip_of (p := 2) (q := 0) (d := 1)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A]
    · norm_num [lat,chart,V,A]
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(0,0),?_⟩
    apply skip_of (p := 1) (q := -1) (d := 1)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A,B]
    · norm_num [lat,chart,V,A,B]; ring
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(1,-1),?_⟩
    apply skip_of (p := 3) (q := 1) (d := 3)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A,B]; nlinarith [rt]
    · norm_num [lat,chart,V,A,B]; ring
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(1,-1),?_⟩
    apply skip_of (p := 3) (q := -1) (d := 3)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A,C]; nlinarith [rt]
    · norm_num [lat,chart,V,A,C]; ring
    · norm_num [checkSq,nonnegative,quad]
  · refine ⟨(1,0),?_⟩
    apply skip_of (p := 1) (q := 1) (d := 1)
    · rw [ns]; norm_num [lat,chart,A,rt]
    · norm_num [lat,chart,U,A,C]
    · norm_num [lat,chart,V,A,C]; ring
    · norm_num [checkSq,nonnegative,quad]

lemma midpoint_cell : Cell A (1/20) (1/128) := by
  refine ⟨fun _ => 129/128,?_,?_⟩
  · intro n hn
    obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := outer_arcs (mem_axes.mp hn)
    have h := Parts.join (by norm_num : (-1/8:ℝ) ∈ Set.Icc (-1) 1) (Parts.exclude hk)
      (Parts.join (by norm_num : (1/8:ℝ) ∈ Set.Icc (-1/8) 1) Parts.middle (Parts.exclude hl))
    exact h.relax (by norm_num)
  · have hcard : axes.card ≤ 6 := by
      simpa [axes] using (List.toFinset_card_le [A,B,C,-A,-B,-C])
    rw [sum_const,nsmul_eq_mul]
    have hh : (axes.card:ℝ) ≤ 6 := by exact_mod_cast hcard
    linarith

theorem midpoint_bound {c : ℂ} {δ : ℝ} (h : ‖c-A‖ + δ ≤ 1/20) :
    envelopeMean c δ ≤ 1/128 :=
  (integral_mono (envelope_integrable c δ) (envelope_integrable A (1/20))
      (fun _ => envelope_mono h)).trans
    (midpoint_cell.bound (by rw [a_unit]; norm_num) (by norm_num) le_rfl)

end Inaba13.Area
