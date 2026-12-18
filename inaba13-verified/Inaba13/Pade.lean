import Inaba13.ConeIntegral

/-! Cheap two-sided integral estimates for g. The two derivative remainders
are signed globally. Rescaling the independent variable before evaluating
them makes their error depend on the interval length. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Area Inaba13.Cone
open MeasureTheory
set_option maxHeartbeats 1800000

def trans (a t : ℝ) := (t-a)/(3+a*t)
def transD (a t : ℝ) := (3+a^2)/(3+a*t)^2
def targetD (z : ℝ) := 3/(1+3*z^2)
def above (z : ℝ) := 3*z*(5+4*z^2)/(5+9*z^2)
def belowG (z : ℝ) := 3*z/(1+z^2)
def aboveD (z : ℝ) := targetD z + 324*z^6/((1+3*z^2)*(5+9*z^2)^2)
def belowD (z : ℝ) := targetD z - 12*z^4/((1+3*z^2)*(1+z^2)^2)

lemma above_deriv (z : ℝ) : HasDerivAt above (aboveD z) z := by
  have hi := hasDerivAt_id' z
  have h := ((hi.const_mul 3).mul (((hi.pow 2).const_mul 4).const_add 5)).div
    (((hi.pow 2).const_mul 9).const_add 5) (by dsimp; positivity)
  refine h.congr_deriv ?_
  unfold aboveD targetD
  norm_num
  field_simp
  ring

lemma below_deriv (z : ℝ) : HasDerivAt belowG (belowD z) z := by
  have hi := hasDerivAt_id' z
  have h := (hi.const_mul 3).div ((hi.pow 2).const_add 1) (by dsimp; positivity)
  refine h.congr_deriv ?_
  unfold belowD targetD
  norm_num
  field_simp
  ring

variable {a b t : ℝ}

lemma trans_pos (h : Interval a b) (ht : t ∈ Set.Icc a b) : 0 < 3+a*t := by
  nlinarith [h.left,h.ord,h.right,ht.1,ht.2,sq_nonneg (a+t)]

lemma trans_deriv (h : Interval a b) (ht : t ∈ Set.Icc a b) :
    HasDerivAt (trans a) (transD a t) t := by
  have hi := hasDerivAt_id' t
  have hh := (hi.sub_const a).div ((hi.const_mul a).const_add 3) (trans_pos h ht).ne'
  refine hh.congr_deriv ?_
  unfold transD
  ring

lemma transformed (h : Interval a b) (ht : t ∈ Set.Icc a b) :
    targetD (trans a t) * transD a t = g t := by
  have hp := trans_pos h ht
  unfold targetD trans transD g
  field_simp
  field_simp
  ring

lemma primitive {F D : ℝ → ℝ} (h : Interval a b) (hc : Continuous D)
    (hd : ∀ z, HasDerivAt F (D z) z) (hz : F 0 = 0) :
    IntervalIntegrable (fun x => D (trans a x)*transD a x) volume a b ∧
    (∫ x in a..b, D (trans a x)*transD a x) = F (trans a b) := by
  have ht : ContinuousOn (trans a) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le h.ord]
    exact fun t ht => (trans_deriv h ht).continuousAt.continuousWithinAt
  have hd' : ContinuousOn (transD a) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le h.ord]
    exact (continuousOn_const).div (by fun_prop) fun t ht => pow_ne_zero 2 (trans_pos h ht).ne'
  have hi : IntervalIntegrable (fun x => D (trans a x)*transD a x) volume a b :=
    ((hc.comp_continuousOn ht).mul hd').intervalIntegrable
  have hh : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (F ∘ trans a) (D (trans a x)*transD a x) x := by
    rw [Set.uIcc_of_le h.ord]
    exact fun t ht => (hd _).comp _ (trans_deriv h ht)
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi]
  simp [trans,hz]

theorem sandwich (h : Interval a b) :
    belowG (trans a b) ≤ (∫ x in a..b, g x) ∧
    (∫ x in a..b, g x) ≤ above (trans a b) := by
  have hc : Continuous targetD := by
    unfold targetD
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)
  obtain ⟨hl,hl'⟩ := primitive h (show Continuous belowD from
    hc.sub ((show Continuous (fun z : ℝ => 12*z^4) by fun_prop).div (by fun_prop)
      fun _ => by positivity)) below_deriv (by norm_num [belowG])
  obtain ⟨hu,hu'⟩ := primitive h (show Continuous aboveD from
    hc.add ((show Continuous (fun z : ℝ => 324*z^6) by fun_prop).div (by fun_prop)
      fun _ => by positivity)) above_deriv (by norm_num [above])
  rw [← hl',← hu']
  have hg := g_cont.intervalIntegrable a b (μ := volume)
  constructor
  · apply intervalIntegral.integral_mono_on h.ord hl hg
    intro x hx
    rw [← transformed h hx]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by unfold transD; positivity)
  · apply intervalIntegral.integral_mono_on h.ord hg hu
    intro x hx
    rw [← transformed h hx]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by unfold transD; positivity)

end Inaba13.Fast
