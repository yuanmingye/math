import Inaba13.Rim

/-! A union bound converts positive probability into a uniform clearance
from the circumference. No independence of the pointwise events is used. -/
noncomputable section
namespace Inaba13.Margin
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] (p : ι → ℂ)

def safeTrials : Set Ω := {u | ∀ i, gap (place u (p i)) < radius}

lemma safe_meas : MeasurableSet (safeTrials p) := by
  unfold safeTrials
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_lt (gap_cont.comp (place_cont _)).measurable measurable_const

lemma loss_bound (u : Ω) : (goodTrials p).indicator (1 : Ω → ℝ) u ≤
    (safeTrials p).indicator 1 u + ∑ i, loss (place u (p i)) := by
  have hn (i : ι) : 0 ≤ loss (place u (p i)) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hs := sum_nonneg (s := (univ : Finset ι))
    (f := fun i => loss (place u (p i))) fun i _ => hn i
  by_cases h : u ∈ goodTrials p
  · rw [Set.indicator_of_mem h,Pi.one_apply]
    by_cases hh : u ∈ safeTrials p
    · rw [Set.indicator_of_mem hh,Pi.one_apply]
      exact le_add_of_nonneg_right hs
    rw [Set.indicator_of_notMem hh,zero_add]
    change ¬∀ i, gap (place u (p i)) < radius at hh
    push_neg at hh
    obtain ⟨i,hi⟩ := hh
    have he : loss (place u (p i)) = 1 :=
      Set.indicator_of_mem (show place u (p i) ∈ rim from ⟨hi,h i⟩) _
    exact he.symm.le.trans (single_le_sum (f := fun i => loss (place u (p i)))
      (fun j _ => hn j) (mem_univ i))
  · rw [Set.indicator_of_notMem h]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) hs

lemma loss_total (hm : Fintype.card ι ≤ 13) :
    sample.real (goodTrials p) ≤ sample.real (safeTrials p) + 0.00000000312 := by
  have hi := fun (i : ι) (_ : i ∈ univ) =>
    loss_int (μ := sample) (place_cont (p i)).measurable
  have ha : Integrable ((goodTrials p).indicator (1 : Ω → ℝ)) sample :=
    (integrable_const (μ := sample) (1:ℝ)).indicator (trials_open p).measurableSet
  have hb : Integrable ((safeTrials p).indicator (1 : Ω → ℝ)) sample :=
    (integrable_const (μ := sample) (1:ℝ)).indicator (safe_meas p)
  have hh := integral_mono ha (hb.add (integrable_finset_sum _ hi)) (loss_bound p)
  rw [integral_add' hb (integrable_finset_sum _ hi),
      integral_indicator_one (trials_open p).measurableSet,integral_indicator_one (safe_meas p),
      integral_finset_sum _ hi] at hh
  have hu := sum_le_sum (s := univ) fun (i : ι) _ => point (p i)
  rw [sum_const,nsmul_eq_mul,card_univ] at hu
  have hn : (Fintype.card ι:ℝ) ≤ 13 := by exact_mod_cast hm
  linarith only [hh,hu,hn]

theorem probability (est : Wide.Estimate)
    (hd : ∀ i j, dist (p i) (p j) ≤ 48) (hm : Fintype.card ι ≤ 13) :
    0.00000000768 < sample.real (safeTrials p) := by
  linarith only [(Joint.arbitrary est p hd hm).2,loss_total p hm]

end Inaba13.Margin
