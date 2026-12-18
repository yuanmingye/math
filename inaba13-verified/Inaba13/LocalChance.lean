import Inaba13.OnePoint

/-! For at most ten points the union bound works at every angle.
For eleven or twelve, there is extra slack in the score estimate. -/
noncomputable section
namespace Inaba13.Groups
open MeasureTheory Margin Finset
open scoped Classical
set_option maxHeartbeats 1500000

abbrev Shift := ℝ × ℝ

def pass (s : Finset ℂ) (r : ℝ) : Set Ω := {u | ∀ x ∈ s, gap (place u x) < r}
def slice (s : Finset ℂ) (r t : ℝ) := {v : Shift | (t,v) ∈ pass s r}
def chance (s : Finset ℂ) (r t : ℝ) := square.real (slice s r t)

variable (s : Finset ℂ) (r t : ℝ)

lemma pass_meas : MeasurableSet (pass s r) := by
  have he : pass s r = {u | ∀ i : s, gap (place u i.val) < r} := by
    ext; simp [pass]
  rw [he,Set.setOf_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt (gap_cont.comp (place_cont i.val)).measurable measurable_const

lemma slice_meas : MeasurableSet (slice s r t) :=
  (measurable_const.prodMk measurable_id) (pass_meas s r)

lemma mean_chance : Integrable (chance s r) uniform ∧
    (∫ t, chance s r t ∂uniform) = sample.real (pass s r) := by
  have hi : Integrable ((pass s r).indicator (1 : Ω → ℝ)) sample :=
    (integrable_const _).indicator (pass_meas s r)
  have he (t : ℝ) : (∫ v, (pass s r).indicator (1 : Ω → ℝ) (t,v) ∂square) =
      chance s r t := integral_indicator_one (slice_meas s r t)
  have ht := hi.integral_prod_left
  have hj := integral_prod _ hi
  rw [← funext he]
  exact ⟨ht,hj.symm.trans (integral_indicator_one (pass_meas s r))⟩

lemma union_bound (hr : radius ≤ r) :
    1 - 0.094 * s.card ≤ chance s r t := by
  let f (i : s) (v : Shift) := 1 - hit (place (t,v) i.val)
  have hf (i : s) (_ : i ∈ univ) : Integrable (f i) square :=
    (integrable_const _).sub (Disks.hit_int radius ((place_cont i.val).measurable.comp
      (measurable_const.prodMk measurable_id)))
  have hm (i : s) : (∫ v, f i v ∂square) ≤ 0.094 := by
    have hi : Integrable (fun v : Shift => hit (place (t,v) i.val)) square :=
      Disks.hit_int radius ((place_cont i.val).measurable.comp (measurable_const.prodMk measurable_id))
    unfold f
    rw [integral_sub (integrable_const _) hi,integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact sub_le_iff_le_add'.mpr (by
      change (1:ℝ) ≤ _ + _
      have hj : 0.906 ≤ ∫ v : Shift, hit (place (t,v) i.val) ∂square := hit_shift (rot t*i.val)
      linarith)
  let g := (slice s r t).indicator (1 : Shift → ℝ)
  have hg : Integrable g square := (integrable_const _).indicator (slice_meas s r t)
  have hp (v : Shift) : 1 ≤ g v + ∑ i, f i v := by
    have hn (i : s) : 0 ≤ f i v := by
      simp only [f,hit,Disks.hit,Set.indicator_apply,Pi.one_apply]
      split <;> norm_num
    by_cases h : v ∈ slice s r t
    · unfold g
      rw [Set.indicator_of_mem h,Pi.one_apply]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => hn i)
    have he : ¬∀ x ∈ s, gap (place (t,v) x) < r := h
    push_neg at he
    obtain ⟨x,hx,hx'⟩ := he
    unfold g
    rw [Set.indicator_of_notMem h,zero_add]
    refine le_trans ?_ (single_le_sum (f := fun i => f i v) (fun i _ => hn i)
      (mem_univ (⟨x,hx⟩ : s)))
    simp only [f,hit,Disks.hit,Set.indicator_apply,Set.mem_setOf_eq,not_lt.mpr (hr.trans hx'),if_false,
      sub_zero,le_refl]
  have hh := integral_mono (integrable_const _) (hg.add (integrable_finset_sum _ hf)) hp
  unfold g at hh hg
  rw [integral_const,integral_add' hg (integrable_finset_sum _ hf),
      integral_indicator_one (slice_meas s r t),integral_finset_sum _ hf] at hh
  simp only [Measure.real,measure_univ, ENNReal.toReal_one, one_smul] at hh
  have ht := sum_le_sum (s := univ) fun (i : s) _ => hm i
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at ht
  unfold chance Measure.real
  linarith only [hh,ht]

lemma ten (hr : radius ≤ r) (hn : s.card ≤ 10) :
    0.75 ^ s.card ≤ chance s r t := by
  refine le_trans ?_ (union_bound s r t hr)
  generalize s.card = n at hn ⊢
  interval_cases n <;> norm_num

lemma pass_one : pass s 1 = goodTrials (fun i : s => i.val) := by
  ext u
  simp [pass,goodTrials]

lemma pass_margin : pass s radius = safeTrials (fun i : s => i.val) := by
  ext u
  simp [pass,safeTrials]

lemma twelve (est : Wide.Estimate) (hd : Small s) (hl : 11 ≤ s.card) (hn : s.card ≤ 12)
    (hr : radius ≤ r) : 0.0000001 < sample.real (pass s r) := by
  let p := fun i : s => i.val
  have hm : Fintype.card s ≤ 12 := by rwa [Fintype.card_coe]
  have hm' : Fintype.card s ≤ 13 := by omega
  have hs : 2 ≤ Fintype.card s := by rw [Fintype.card_coe]; omega
  have h := Joint.average p hm'
  have hle := Deep.cap_le p
  have he := (Wide.expected_le p est Subtype.val_injective (fun i j => hd _ i.property _ j.property)
    ).trans_lt (Wide.cost_twelve p hs hm)
  have hp : (0:ℝ) < ((Fintype.card s - 1 : ℕ):ℝ) := by
    exact_mod_cast (show 0 < Fintype.card s - 1 by omega)
  have hg : 0.0000002 < sample.real (goodTrials p) := by
    unfold Joint.coeff Joint.factor at h
    by_contra! h'
    nlinarith only [he,h,hp,h',hle]
  have hh : 0.0000001 < sample.real (pass s radius) := by
    rw [pass_margin]
    change 0.0000001 < sample.real (safeTrials p)
    linarith only [loss_total p hm',hg]
  exact hh.trans_le (measureReal_mono fun _ hu x hx => lt_of_lt_of_le (hu x hx) hr)

/-- Reserve a factor 3/4 for each point outside the distinguished block.
There are no more than 13 minus the cardinality of the block. -/
lemma allowance (est : Wide.Estimate) (hd : Small s) (hn : s.card ≤ 13)
    {c : ℝ} (hr : radius ≤ r) (hc : c ≤ 0.00000002)
    (h₁ : c < sample.real (pass s r)) :
    c < 0.75 ^ (13 - s.card) * sample.real (pass s r) := by
  rcases lt_or_eq_of_le hn with hn'|hn'
  · by_cases hu : s.card ≤ 10
    · obtain ⟨hi,he⟩ := mean_chance s r
      have hm := integral_mono (integrable_const _) hi (fun t => ten s r t hr hu)
      rw [integral_const,he] at hm
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hm
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hm (by positivity :
        (0:ℝ) ≤ 0.75^(13-s.card)))
      rw [← pow_add,Nat.sub_add_cancel hn]
      norm_num
      linarith
    have h := twelve s r est hd (by omega) (by omega) hr
    have hh : (0.75:ℝ)^2 ≤ 0.75^(13-s.card) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h' := mul_le_mul hh h.le (by norm_num) (by positivity)
    exact lt_of_lt_of_le (by linarith) h'
  · simpa [hn'] using h₁

end Inaba13.Groups
