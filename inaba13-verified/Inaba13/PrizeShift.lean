import Inaba13.Potential

/-!
Average the signed majorant over a translated fundamental cell. The
periodicity argument removes the choice of the first point's origin.
-/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory Short Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι)

lemma prize_add (z : ℂ) (k : ℤ × ℤ) : prize v i (z+lat k) = prize v i z := by
  simp only [prize,Set.indicator_apply,Pi.one_apply,exposed_add,winner_add]

lemma prize_int (c : ℂ) :
    Integrable (fun p : ℝ × ℝ => prize v i (c+chart p.1 p.2)) square := by
  let u (p : ℝ × ℝ) := c + chart p.1 p.2
  have hm : Measurable u := measurable_const.add chart_cont.measurable
  have hv := (integrable_const (μ := square) (1:ℝ)).indicator (hm (exposed_meas v i))
  have hs := (integrable_const (μ := square) (1:ℝ)).indicator (hm (winner_meas v i))
  exact hv.sub (hs.const_mul factor)

lemma prize_zero : Integrable (fun p : ℝ × ℝ => prize v i (chart p.1 p.2)) square := by
  simpa using prize_int v i 0

omit [Fintype ι] in
lemma periodic_mean (F : ℂ → ℝ) (hF : ∀ z k, F (z+lat k) = F z) (c : ℂ)
    (hi : Integrable (fun p : ℝ × ℝ => F (c+chart p.1 p.2)) square)
    (hj : Integrable (fun p : ℝ × ℝ => F (chart p.1 p.2)) square) :
    (∫ p : ℝ × ℝ, F (c+chart p.1 p.2) ∂square) =
      ∫ p : ℝ × ℝ, F (chart p.1 p.2) ∂square := by
  rw [integral_prod _ hi,integral_prod _ hj]
  obtain ⟨r,s,rfl⟩ := chart_surj c
  let f (a : ℝ) := ∫ b, F (chart a b) ∂uniform
  have he (a b : ℝ) : F (chart (a+1) b) = F (chart a b) := by
    have h : chart (a+1) b = chart a b + lat (1,0) := by simp [lat,← chart_add]
    rw [h,hF]
  have hf : Function.Periodic f 1 := by
    intro a
    unfold f
    simp only [he]
  refine Eq.trans ?_ (unit_shift hf r)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun a => ?_
  have hp : Function.Periodic (fun b => F (chart (a+r) b)) 1 := by
    intro b
    have h : chart (a+r) (b+1) = chart (a+r) b + lat (0,1) := by simp [lat,← chart_add]
    simp only [h,hF]
  simp_rw [← chart_add,add_comm r a,add_comm s]
  exact unit_shift hp s

lemma prize_shift (c : ℂ) :
    (∫ p : ℝ × ℝ, prize v i (c + chart p.1 p.2) ∂square) =
      ∫ p : ℝ × ℝ, prize v i (chart p.1 p.2) ∂square :=
  periodic_mean (prize v i) (prize_add v i) c (prize_int v i c) (prize_zero v i)

theorem prize_bound (c : ℂ) (hm : Fintype.card ι ≤ 13) :
    (∫ p : ℝ × ℝ, prize v i (c + chart p.1 p.2) ∂square) ≤ 0.00026 := by
  rw [prize_shift]
  obtain ⟨g,h⟩ := majorant v i hm
  obtain ⟨ha,hb⟩ := periodize_upper h.int
    (fun z hz => lt_trans (h.neg z hz).1 (by norm_num))
  refine le_trans (integral_mono_ae (prize_zero v i) hb ?_) (ha.trans ?_)
  · have hbox : ∀ᵐ p : ℝ × ℝ ∂square, p ∈ cube := by
      unfold square uniform cube
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hbox] with p hp
    exact h.dominates hp.1 hp.2
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt 3)).mpr
    have hs : 1.731 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [h.budget]

end Inaba13.Joint
