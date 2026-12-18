import Inaba13.LowScore
import Inaba13.Discount
import Inaba13.Probability

/-!
A quantitative bound for independent random rotation and translation.
The inner average is taken first so the auxiliary rectangles can be
chosen for each fixed angle separately.
-/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] (x : ι → ℂ)

def tally (u : ℝ × ℝ) := totalScore fun i => x i + chart u.1 u.2
def hit (u : ℝ × ℝ) : ℝ := (success x).indicator 1 (chart u.1 u.2)

lemma tally_int : Integrable (tally x) square := by
  have hi (i : ι) : Measurable fun u : ℝ × ℝ => x i + chart u.1 u.2 :=
    measurable_const.add chart_cont.measurable
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_score (hi i) ((hi j).sub (hi i))

def cut (u : ℝ × ℝ) := min (tally x u) ((Fintype.card ι - 1 : ℕ):ℝ)
lemma cut_int : Integrable (cut x) square := (tally_int x).inf (integrable_const _)

lemma hit_int : Integrable (hit x) square :=
  (integrable_const (μ := square) (1:ℝ)).indicator (chart_cont.measurable (success_meas x))

lemma marks_bound (hm : Fintype.card ι ≤ 13) :
    Integrable (fun u : ℝ × ℝ => marks x (chart u.1 u.2)) square ∧
    (∫ u : ℝ × ℝ, marks x (chart u.1 u.2) ∂square) ≤ 0.00338 := by
  have hi := fun (i : ι) (_ : i ∈ univ) => prize_int (rel x i) i (x i)
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold marks
  rw [integral_finset_sum _ hi]
  apply le_trans (b := ∑ _i : ι, (0.00026:ℝ))
  · exact sum_le_sum fun i _ => prize_bound _ i _ hm
  rw [sum_const,nsmul_eq_mul,card_univ]
  linarith [show (Fintype.card ι : ℝ) ≤ 13 by exact_mod_cast hm]

theorem fixed (hm : Fintype.card ι ≤ 13) :
    ((Fintype.card ι - 1 : ℕ):ℝ) ≤ (∫ u, cut x u ∂square) +
    ((Fintype.card ι - 1 : ℕ):ℝ) * (coeff * (∫ u, hit x u ∂square) + 0.00338) := by
  let m := ((Fintype.card ι - 1 : ℕ):ℝ)
  obtain ⟨hi,hb⟩ := marks_bound x hm
  have hh := (hit_int x).const_mul coeff
  have hs := integral_mono (integrable_const (μ := square) m)
    ((cut_int x).add ((hh.add hi).const_mul m)) (fun u => pointwise x hm (chart u.1 u.2))
  rw [integral_const,integral_add' (cut_int x) ((hh.add hi).const_mul m),
    integral_const_mul,integral_add' hh hi,integral_const_mul] at hs
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hs
  exact hs.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by unfold m; positivity)))

theorem average (hm : Fintype.card ι ≤ 13) :
    ((Fintype.card ι - 1 : ℕ):ℝ) ≤ (∫ u, Deep.cap x u ∂sample) +
    ((Fintype.card ι - 1 : ℕ):ℝ) * (coeff * sample.real (goodTrials x) + 0.00338) := by
  let m := ((Fintype.card ι - 1 : ℕ):ℝ)
  let B := goodTrials x
  have hme : MeasurableSet B := (trials_open x).measurableSet
  have hi : Integrable (B.indicator (1 : Ω → ℝ)) sample := (integrable_const _).indicator hme
  have hf (t : ℝ) :
      m ≤ (∫ p, Deep.cap x (t,p) ∂square) + m *
        (coeff * (∫ p, B.indicator (1 : Ω → ℝ) (t,p) ∂square) + 0.00338) := by
    let y (i : ι) := rot t * x i
    have he (p : ℝ × ℝ) : B.indicator (1 : Ω → ℝ) (t,p) = hit y p := by
      simp only [B,Set.indicator_apply,goodTrials,hit,success,Set.mem_setOf_eq,place,y,Pi.one_apply]
      simp_rw [add_comm (chart p.1 p.2)]
    simp_rw [he]
    exact fixed y hm
  have ht := (Deep.cap_int x).integral_prod_left
  have hh := hi.integral_prod_left.const_mul coeff
  have hc := integrable_const (μ := uniform) (0.00338:ℝ)
  have hs := integral_mono (integrable_const (μ := uniform) m) (ht.add ((hh.add hc).const_mul m)) hf
  rw [integral_const,integral_add' ht ((hh.add hc).const_mul m),
    integral_const_mul,integral_add' hh hc,integral_const_mul,integral_const] at hs
  rw [← integral_prod _ (Deep.cap_int x), ← integral_prod _ hi, integral_indicator_one hme] at hs
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hs

theorem quantitative (est : Wide.Estimate)
    (hp : Function.Injective x) (hd : ∀ i j, dist (x i) (x j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.0000000108 < sample.real (goodTrials x) := by
  have he := Deep.capped_mean est x hp hd hn hm
  have h := average x hm
  have hs : (0:ℝ) < ((Fintype.card ι - 1 : ℕ):ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
  unfold coeff factor at h
  by_contra! h'
  nlinarith only [he,h,hs,h']

end Inaba13.Joint
