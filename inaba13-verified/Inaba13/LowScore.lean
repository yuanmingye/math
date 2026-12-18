import Inaba13.PrizeShift

/-! A low score forces either immediate coverage or an exposed direction.
The signed terms below are exactly the ones controlled by prize_bound. -/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] (x : ι → ℂ)

def rel (i j : ι) := x j - x i

def marks (z : ℂ) := ∑ i, prize (rel x i) i (x i+z)

lemma winner_count (z : ℂ) :
    (∑ i, (winner (rel x i) i).indicator (1 : ℂ → ℝ) (x i+z)) ≤
      (success x).indicator 1 z := by
  have key (i : ι) (h : x i+z ∈ winner (rel x i) i) (j : ι) (hji : j ≠ i) :
      gap (x j+z) < gap (x i+z) := by
    have hj := h.2 j ((mem_others i j).mpr hji)
    rwa [show x i+z+rel x i j = x j+z by unfold rel; ring] at hj
  by_cases he : ∃ i, x i+z ∈ winner (rel x i) i
  · obtain ⟨i,hi⟩ := he
    have hs : z ∈ success x := by
      intro j
      rw [add_comm]
      rcases eq_or_ne j i with rfl|h
      · exact hi.1
      · exact (key i hi j h).trans hi.1
    rw [sum_eq_single_of_mem i (mem_univ i),Set.indicator_of_mem hi,Set.indicator_of_mem hs]
    · exact le_rfl
    · intro j _ hji
      apply Set.indicator_of_notMem
      exact fun hj => lt_asymm (key i hi j hji) (key j hj i hji.symm)
  · push_neg at he
    rw [sum_eq_zero (fun i _ => Set.indicator_of_notMem (he i) _)]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma marks_lower (z : ℂ) :
    (∑ i, (exposed (rel x i) i).indicator (1 : ℂ → ℝ) (x i+z)) -
      factor * (success x).indicator 1 z ≤ marks x z := by
  unfold marks prize
  rw [sum_sub_distrib,← mul_sum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (winner_count x z) factor_pos.le) _

lemma low_exposes (hm : Fintype.card ι ≤ 13) (z : ℂ) (hu : z ∉ success x)
    (ht : totalScore (fun i => x i+z) < ((Fintype.card ι - 1 : ℕ) : ℝ)) :
    ∃ i, x i + z ∈ exposed (rel x i) i := by
  have hb : ∃ l, 1 ≤ gap (x l+z) := by
    by_contra! h
    exact hu (fun j => by rw [add_comm]; exact h j)
  obtain ⟨l,hl⟩ := hb
  let y (i : ι) := x i+z
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ (fun i => gap (y i)) ⟨l,mem_univ _⟩
  have hi' : 1 ≤ gap (y i) := hl.trans (hmax _ (mem_univ _))
  have hrow (j : ι) : gap (y i + (y j - y i)) ≤ gap (y i) := by
    rw [add_sub_cancel]
    exact hmax _ (mem_univ _)
  have hlt : (∑ j ∈ others i, score (y i) (y j-y i)) < ((Fintype.card ι - 1 : ℕ) : ℝ) :=
    (single_le_sum (f := fun t => ∑ j ∈ others t, score (y t) (y j-y t))
      (fun _ _ => sum_nonneg fun _ _ => (score_range _ _).1) hi).trans_lt ht
  have hnear : ¬79/75 < gap (y i)^2 := by
    intro hfar
    simp only [score,if_pos (hrow _),if_pos hfar,sum_const,others_card,
      nsmul_eq_mul,mul_one,lt_self_iff_false] at hlt
  obtain ⟨k,hk⟩ := nearest (y i)
  refine ⟨i,hi',show gap (y i) < 1.027 by nlinarith,k,hk,?_⟩
  intro j hj
  by_contra! he
  have hb' : blocked (y i) (y j-y i) := by
    refine ⟨k,hk,?_⟩
    rwa [show y j-y i = rel x i j by unfold rel y; ring]
  have hsc : score (y i) (y j-y i) = 12 := by
    unfold score
    rw [if_pos (hrow j),if_neg hnear,if_pos ⟨hi',hb'⟩]
  have hs := single_le_sum (f := fun j => score (y i) (y j-y i))
    (fun _ _ => (score_range _ _).1) hj
  dsimp only at hs
  rw [hsc] at hs
  have hn : ((Fintype.card ι - 1 : ℕ):ℝ) ≤ 12 := by
    exact_mod_cast (show Fintype.card ι - 1 ≤ 12 by omega)
  linarith

def coeff : ℝ := factor + 1

theorem pointwise (hm : Fintype.card ι ≤ 13) (z : ℂ) :
    ((Fintype.card ι - 1 : ℕ):ℝ) ≤ min (totalScore (fun i => x i+z))
      ((Fintype.card ι - 1 : ℕ):ℝ) +
    ((Fintype.card ι - 1 : ℕ):ℝ) * (coeff * (success x).indicator 1 z + marks x z) := by
  let m := ((Fintype.card ι - 1 : ℕ):ℝ)
  let T := totalScore (fun i => x i+z)
  let B (i : ι) := (exposed (rel x i) i).indicator (1 : ℂ → ℝ) (x i+z)
  have hb (i : ι) : 0 ≤ B i := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have ht : 0 ≤ T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (score_range _ _).1
  have hn : 0 ≤ m := by unfold m; positivity
  have eq : m ≤ min T m + m*((success x).indicator 1 z + ∑ i, B i) := by
    have hs : 0 ≤ ∑ i, B i := sum_nonneg fun i _ => hb i
    by_cases he : z ∈ success x
    · rw [Set.indicator_of_mem he,Pi.one_apply]
      have hmin : 0 ≤ min T m := le_min ht hn
      nlinarith
    rw [Set.indicator_of_notMem he,zero_add]
    rcases le_or_gt m T with h|h
    · rw [min_eq_right h]
      exact le_add_of_nonneg_right (mul_nonneg hn hs)
    rw [min_eq_left h.le]
    obtain ⟨i,hi⟩ := low_exposes x hm z he h
    have hi' : B i = 1 := Set.indicator_of_mem hi _
    have h₁ : 1 ≤ ∑ i, B i :=
      hi'.symm.le.trans (single_le_sum (f := B) (fun i _ => hb i) (mem_univ i))
    nlinarith
  refine eq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hn))
  unfold coeff B
  linarith only [marks_lower x z]

end Inaba13.Joint
