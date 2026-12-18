import Inaba13.Align
import Inaba13.Neighbors

/-! A capped first moment with a simultaneous two-point correction.
When two gaps are deep, the two largest rows already contribute ≥23,
so replacing the score by its minimum with 12 saves at least 11. -/
noncomputable section
namespace Inaba13.Deep
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 900000
variable {ι : Type*} [Fintype ι]

def subtotal (x : ι → ℂ) (i : ι) := ∑ j ∈ others i, score (x i) (x j-x i)

lemma rows (x : ι → ℂ) (hn : Fintype.card ι = 13) {a b : ι} (hne : a ≠ b)
    (ha : 79/75 < gap (x a)^2) (hb : 79/75 < gap (x b)^2) : 23 ≤ totalScore x := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ (fun i => gap (x i)) ⟨a,mem_univ _⟩
  have above {k l : ι} (h : 79/75 < gap (x k)^2) (he : gap (x k) ≤ gap (x l)) :
      79/75 < gap (x l)^2 := lt_of_lt_of_le h (pow_le_pow_left₀ Metric.infDist_nonneg he 2)
  have far₁ := above ha (hmax a (mem_univ _))
  have hex : ∃ k ∈ others i, 79/75 < gap (x k)^2 := by
    by_cases h : a=i
    · exact ⟨b,(mem_others _ _).mpr (by rw [← h]; exact hne.symm),hb⟩
    exact ⟨a,(mem_others _ _).mpr h,ha⟩
  obtain ⟨k,hk,he⟩ := hex
  obtain ⟨j,hj,hsecond⟩ := exists_max_image (others i) (fun j => gap (x j)) ⟨k,hk⟩
  have far₂ := above he (hsecond k hk)
  have val (l k : ι) (h : 79/75 < gap (x l)^2) (he : gap (x k) ≤ gap (x l)) :
      score (x l) (x k-x l) = 1 := by
    unfold score
    rw [add_sub_cancel, if_pos he, if_pos h]
  have first : subtotal x i = 12 := by
    unfold subtotal
    rw [sum_congr rfl (g := fun _ => 1) (fun k _ => val i k far₁ (hmax k (mem_univ _)))]
    norm_num [hn]
  have hji := (mem_others i j).mp hj
  have second : 11 ≤ subtotal x j := by
    unfold subtotal
    have hji' : i ∈ others j := (mem_others _ _).mpr hji.symm
    rw [← sum_erase_add _ _ hji']
    apply le_add_of_le_of_nonneg _ (score_range _ _).1
    have hh (l) (hl : l ∈ (others j).erase i) : score (x j) (x l-x j) = 1 :=
      val j l far₂ (hsecond l ((mem_others _ _).mpr (mem_erase.mp hl).1))
    rw [sum_congr rfl hh,sum_const,card_erase_of_mem hji',others_card,hn]
    norm_num
  have nn (i) : 0 ≤ subtotal x i :=
    sum_nonneg fun _ _ => (score_range _ _).1
  have hrest := single_le_sum (f := subtotal x) (fun l _ => nn l) hj
  change 23 ≤ ∑ l, subtotal x l
  rw [← sum_erase_add _ _ hi]
  unfold others at hrest
  linarith only [hrest,first,second]

def cap (p : ι → ℂ) (u : Ω) := min (trial p u) (((Fintype.card ι-1 : ℕ):ℝ))

lemma cap_int (p : ι → ℂ) : Integrable (cap p) sample :=
  (trial_integrable p).inf (integrable_const _)

lemma refund (p : ι → ℂ) (hn : Fintype.card ι = 13) (i j : ι)
    (h : critical (dist (p i) (p j))) :
    (∫ u, cap p u ∂sample) + 11*(0.0116/12) ≤ ∫ u, trial p u ∂sample := by
  let f := fun u => dark (place u (p i)) (place u (p j))
  have hne : i ≠ j := by
    rintro rfl
    exact (by norm_num [critical] at h)
  have hf : Integrable f sample := dark_int (place_cont _).measurable (place_cont _).measurable
  have hs (u : Ω) : cap p u + 11*f u ≤ trial p u := by
    unfold f dark
    split
    · next hh =>
      have hv : 23 ≤ trial p u :=
        rows (fun i => place u (p i)) hn hne hh.1 hh.2
      have hc : cap p u ≤ 12 := by
        unfold cap
        rw [hn]
        exact min_le_right _ _
      linarith
    · rw [mul_zero, add_zero]
      exact min_le_left _ _
  have hi := integral_mono ((cap_int p).add (hf.const_mul 11)) (trial_integrable p) hs
  rw [integral_add' (cap_int p) (hf.const_mul 11),integral_const_mul] at hi
  have hb : 0.0116/12 ≤ ∫ u, f u ∂sample := both _ _ h
  linarith only [hb,hi]

theorem capped_mean (est : Wide.Estimate) (p : ι → ℂ)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    (∫ u, cap p u ∂sample) < 0.99366*((Fintype.card ι-1 : ℕ):ℝ) := by
  have hc : (∫ u, cap p u ∂sample) ≤ ∫ u, trial p u ∂sample :=
    integral_mono (cap_int p) (trial_integrable p) (fun _ => min_le_left _ _)
  have hu := hc.trans (Wide.expected_le p est hp hd)
  by_cases he : Fintype.card ι = 13
  · by_cases ht : ∃ i j, critical (dist (p i) (p j))
    · obtain ⟨i,j,hij⟩ := ht
      have hb := Wide.expected p est hp hd hn hm
      have hf := refund p he i j hij
      rw [he] at hb ⊢
      norm_num at hb ⊢
      linarith only [hf,hb]
    push Not at ht
    have hb (i j : ι) : Wide.cost (dist (p i) (p j)) ≤ 0.076176231 := by
      unfold Wide.cost Wide.ceiling
      rw [if_neg (ht i j)]
      split <;> norm_num
    refine lt_of_le_of_lt (hu.trans (sum_le_sum fun i _ =>
      sum_le_sum fun j _ => hb i j)) ?_
    simp only [sum_const,nsmul_eq_mul,others_card,card_univ,he]
    norm_num
  · have hs := Wide.cost_twelve p hn (by omega)
    have hp' : 0 < ((Fintype.card ι-1 : ℕ):ℝ) := by
      exact_mod_cast (show 0 < Fintype.card ι-1 by omega)
    exact (hu.trans_lt hs).trans (mul_lt_mul_of_pos_right (by norm_num) hp')

lemma cap_le (p : ι → ℂ) : (∫ u, cap p u ∂sample) ≤ ∫ u, trial p u ∂sample :=
  integral_mono (cap_int p) (trial_integrable p) (fun _ => min_le_left _ _)

def low (p : ι → ℂ) : Set Ω := {u | trial p u < ((Fintype.card ι-1:ℕ):ℝ)}

lemma low_meas (p : ι → ℂ) : MeasurableSet (low p) := by
  have hp (i : ι) := (place_cont (p i)).measurable
  have h : Measurable (trial p) :=
    Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      measurable_score (hp i) ((hp j).sub (hp i)))
  exact measurableSet_lt h measurable_const

theorem low_probability (est : Wide.Estimate) (p : ι → ℂ)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.00634 < sample.real (low p) := by
  let m := ((Fintype.card ι - 1 : ℕ) : ℝ)
  have hpos : 0 < m := by unfold m; exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
  have hf : Integrable (fun u => m * (low p)ᶜ.indicator (1 : Ω → ℝ) u) sample :=
    ((integrable_const (μ := sample) (1 : ℝ)).indicator (low_meas p).compl).const_mul m
  have hl := integral_mono hf (cap_int p) (fun u => by
    dsimp only
    by_cases hu : u ∈ (low p)ᶜ
    · rw [Set.indicator_of_mem hu,Pi.one_apply,mul_one]
      exact le_min (le_of_not_gt hu) le_rfl
    · rw [Set.indicator_of_notMem hu,mul_zero]
      exact le_min (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (score_range _ _).1) hpos.le)
  rw [integral_const_mul,integral_indicator_one (low_meas p).compl,
      measureReal_compl (low_meas p),show sample.real Set.univ = 1 by simp [Measure.real]] at hl
  have hc : m * (1-sample.real (low p)) < 0.99366*m := hl.trans_lt (capped_mean est p hp hd hn hm)
  by_contra! he
  nlinarith only [he,hpos,hc]

theorem angles (est : Wide.Estimate) (p : ι → ℂ)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.00634 < uniform.real (goodAngles p) := by
  let B := goodAngles p ×ˢ (Set.univ : Set (ℝ × ℝ))
  have hb : sample.real B = uniform.real (goodAngles p) := by
    simp only [Measure.real,B,sample,Measure.prod_prod,measure_univ,mul_one]
  rw [← hb]
  apply (low_probability est p hp hd hn hm).trans_le
  refine measureReal_mono fun u hu => ⟨?_,Set.mem_univ _⟩
  by_contra h
  change trial p u < ((Fintype.card ι-1:ℕ):ℝ) at hu
  apply not_le.mpr hu
  apply noShift_total _ hn hm
  intro b
  by_contra! hh
  apply h
  refine ⟨chart u.2.1 u.2.2+b, fun i => ?_⟩
  rw [← add_assoc]
  exact hh i

end Inaba13.Deep
