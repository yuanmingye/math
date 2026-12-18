import Inaba13.RepairStep

/-! A lower bound for the measure of the event tested by the corrected
sampler. No choice of the maximizer or of a nearest lattice point needs
to be measurable, since the event itself is a countable union. -/
noncomputable section
namespace Inaba13.Repair
open MeasureTheory Joint Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] (x : ι → ℂ)

def accepted : Set Ω := {u | ready (fun i => place u (x i))}
lemma accepted_meas : MeasurableSet (accepted x) :=
  ready_meas (fun i => (place_cont (x i)).measurable)

def losses (z : ℂ) := ∑ i, loss (rel x i) i (x i+z)

lemma losses_nn (z : ℂ) : 0 ≤ losses x z :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma losses_le (hm : Fintype.card ι ≤ 13) :
    Integrable (fun u : ℝ × ℝ => losses x (chart u.1 u.2)) square ∧
    (∫ u : ℝ × ℝ, losses x (chart u.1 u.2) ∂square) ≤ (Fintype.card ι:ℝ) * 0.0002602 := by
  have hi := fun (i : ι) (_ : i ∈ univ) => loss_int (rel x i) i (x i)
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold losses
  rw [integral_finset_sum _ hi]
  apply le_trans (b := ∑ _i : ι, (0.0002602:ℝ))
  · exact sum_le_sum fun i _ => loss_bound _ i _ hm
  rw [sum_const,nsmul_eq_mul,card_univ]

lemma good (z : ℂ) (h : losses x z < 1) : ∀ i, x i+z ∉ trouble (rel x i) i := by
  intro i he
  have hp := single_le_sum (s := univ) (f := fun j => loss (rel x j) j (x j+z))
    (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (mem_univ i)
  exact not_le.mpr h (le_trans (le_of_eq (Set.indicator_of_mem he (1 : ℂ → ℝ)).symm) hp)

lemma free (z : ℂ) (h : losses x z < 1) (hs : z ∈ success x) :
    ready (fun i => x i+z) := by
  refine Or.inl fun i => ?_
  have ht := hs i
  rw [add_comm] at ht
  obtain ⟨k,hk⟩ := nearest (x i+z)
  by_contra! he
  apply good x z h i
  exact ⟨k,Or.inl ⟨by rw [← hk]; exact he.le,by rwa [← hk]⟩⟩

lemma fixed (hm : Fintype.card ι ≤ 13) (t : ℝ) :
    ((Fintype.card ι - 1 : ℕ):ℝ) ≤ (∫ p, Deep.cap x (t,p) ∂square) +
    ((Fintype.card ι - 1 : ℕ):ℝ) * ((∫ p, (accepted x).indicator (1 : Ω → ℝ) (t,p) ∂square)
      + 0.0033826) := by
  let m := ((Fintype.card ι - 1 : ℕ):ℝ)
  let y (i : ι) := rot t * x i
  let J (p : ℝ × ℝ) := (accepted x).indicator (1 : Ω → ℝ) (t,p)
  have hj : Integrable J square :=
    (integrable_const (μ := square) (1:ℝ)).indicator
      ((measurable_const.prodMk measurable_id) (accepted_meas x))
  obtain ⟨hi,hb⟩ := losses_le y hm
  have hp (p : ℝ × ℝ) : m ≤ cut y p + m * (J p + losses y (chart p.1 p.2)) := by
    have hn : 0 ≤ m := by unfold m; positivity
    have hu : 0 ≤ tally y p :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => (score_range _ _).1
    have hh : 0 ≤ J p := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hl := losses_nn y (chart p.1 p.2)
    change m ≤ min (tally y p) m + m * (J p + losses y (chart p.1 p.2))
    rcases le_or_gt m (tally y p) with h|h
    · rw [min_eq_right h]
      exact le_add_of_nonneg_right (mul_nonneg hn (add_nonneg hh hl))
    rw [min_eq_left h.le]
    have ha : 1 ≤ J p + losses y (chart p.1 p.2) := by
      rcases le_or_gt 1 (losses y (chart p.1 p.2)) with hk|hk
      · exact hk.trans (le_add_of_nonneg_left hh)
      have hu' : (t,p) ∈ accepted x := low y hm _ h (good y _ hk)
      unfold J
      rw [Set.indicator_of_mem hu',Pi.one_apply]
      exact le_add_of_nonneg_right hl
    exact (le_mul_of_one_le_right hn ha).trans (le_add_of_nonneg_left hu)
  have hs := integral_mono (integrable_const (μ := square) m)
    ((cut_int y).add ((hj.add hi).const_mul m)) hp
  rw [integral_const,integral_add' (cut_int y) ((hj.add hi).const_mul m),
    integral_const_mul,integral_add' hj hi] at hs
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hs
  have hb' : (∫ u : ℝ × ℝ, losses y (chart u.1 u.2) ∂square) ≤ 0.0033826 := by
    linarith only [hb,show (Fintype.card ι : ℝ) ≤ 13 by exact_mod_cast hm]
  exact hs.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb') (by unfold m; positivity)))

theorem average (hm : Fintype.card ι ≤ 13) :
    ((Fintype.card ι - 1 : ℕ):ℝ) ≤ (∫ u, Deep.cap x u ∂sample) +
    ((Fintype.card ι - 1 : ℕ):ℝ) * (sample.real (accepted x) + 0.0033826) := by
  let m := ((Fintype.card ι - 1 : ℕ):ℝ)
  have hi : Integrable ((accepted x).indicator (1 : Ω → ℝ)) sample :=
    (integrable_const _).indicator (accepted_meas x)
  have ht := (Deep.cap_int x).integral_prod_left
  have hh := hi.integral_prod_left
  have hc := integrable_const (μ := uniform) (0.0033826:ℝ)
  have hs := integral_mono (integrable_const (μ := uniform) m) (ht.add ((hh.add hc).const_mul m))
    (fixed x hm)
  rw [integral_const,integral_add' ht ((hh.add hc).const_mul m),
    integral_const_mul,integral_add' hh hc,integral_const] at hs
  rw [← integral_prod _ (Deep.cap_int x), ← integral_prod _ hi,
      integral_indicator_one (accepted_meas x)] at hs
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hs

theorem probability (est : Wide.Estimate)
    (hp : Function.Injective x) (hd : ∀ i j, dist (x i) (x j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.0029574 < sample.real (accepted x) := by
  have he := Deep.capped_mean est x hp hd hn hm
  have h := average x hm
  have hs : (0:ℝ) < ((Fintype.card ι - 1 : ℕ):ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
  by_contra! h'
  nlinarith only [he,h,hs,h']

end Inaba13.Repair
