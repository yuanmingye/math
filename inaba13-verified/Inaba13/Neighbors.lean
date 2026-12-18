import Inaba13.Correction
import Inaba13.FineBase

/-! Within the critical graph the neighbours of each vertex form a
triangle-free graph. Counting the edges they send out gives a useful
trade-off between the number of critical and long pairs. -/

noncomputable section
namespace Inaba13.Wide
open Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] (p : ι → ℂ)

def N (i : ι) := univ.filter fun j => critical (dist (p i) (p j))
def M (i : ι) := univ.filter fun j => dist (p i) (p j) ≤ 65/16
def deg (i : ι) : ℝ := (N p i).card
def size (i : ι) : ℝ := (M p i).card

lemma adj {i j : ι} : j ∈ N p i ↔ critical (dist (p i) (p j)) := by simp [N]
lemma rev {i j : ι} : j ∈ N p i ↔ i ∈ N p j := by rw [adj,adj,dist_comm]
lemma core (i : ι) : i ∈ M p i := by norm_num [M]
lemma within (i : ι) : N p i ⊆ M p i := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,by linarith [((adj p).mp hj).2]⟩
lemma common (i : ι) {j : ι} (h : j ∈ N p i) : N p j ⊆ M p i := by
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,by
    linarith [dist_triangle (p i) (p j) (p k),((adj p).mp h).2,((adj p).mp hk).2]⟩

def innerDeg (i j : ι) : ℝ := (N p i ∩ N p j).card

lemma triangle_free {i j k : ι} (hj : j ∈ N p i) (hk : k ∈ N p i ∩ N p j) :
    innerDeg p i j + innerDeg p i k ≤ deg p i := by
  have h : Disjoint (N p i ∩ N p j) (N p i ∩ N p k) := by
    apply disjoint_left.mpr
    intro t h₁ h₂
    simp only [mem_inter,adj] at hj hk h₁ h₂
    exact four_points _ _ _ _ hj hk.1 h₁.1 hk.2 h₁.2 h₂.2
  have hs : N p i ∩ N p j ∪ (N p i ∩ N p k) ⊆ N p i :=
    union_subset (inter_subset_left) (inter_subset_left)
  have hc := card_le_card hs
  rw [card_union_of_disjoint h] at hc
  unfold innerDeg deg
  exact_mod_cast hc

lemma inside (i : ι) (hi : (N p i).Nonempty) :
    ∑ j ∈ N p i, innerDeg p i j ≤ (deg p i)^2/2 := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image (N p i) (innerDeg p i) hi
  let S := N p i ∩ N p j
  have hs : S ⊆ N p i := inter_subset_left
  have h₁ := sum_le_card_nsmul (N p i \ S) (innerDeg p i) (innerDeg p i j)
    (fun k hk => hmax k (mem_sdiff.mp hk).1)
  have h₂ := sum_le_card_nsmul S (innerDeg p i) (deg p i - innerDeg p i j)
    (fun k hk => by linarith [triangle_free p hj hk])
  have h₃ := add_le_add h₁ h₂
  rw [sum_sdiff hs,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs)] at h₃
  change _ ≤ (deg p i - innerDeg p i j)*innerDeg p i j +
    innerDeg p i j*(deg p i - innerDeg p i j) at h₃
  nlinarith [sq_nonneg (deg p i-2*innerDeg p i j)]

lemma cap_row (i : ι) {j : ι} (hj : j ∈ N p i) :
    deg p j ≤ size p i - deg p i + innerDeg p i j := by
  have h := card_le_card (union_subset (within p i) (common p i hj))
  have h' : (N p i).card + (N p j).card ≤ (M p i).card + (N p i ∩ N p j).card :=
    (card_union_add_card_inter _ _).symm.le.trans (Nat.add_le_add_right h _)
  have h'' : deg p i + deg p j ≤ size p i + innerDeg p i j := by
    unfold size deg innerDeg
    exact_mod_cast h'
  linarith

lemma row (i : ι) :
    deg p i/2 + ∑ j ∈ N p i, deg p j / deg p i ≤ size p i := by
  by_cases hi : (N p i).Nonempty
  · have hp : 0 < deg p i := by unfold deg; exact_mod_cast card_pos.mpr hi
    rw [← sum_div,add_comm,← le_sub_iff_add_le,div_le_iff₀ hp]
    have h := sum_le_sum fun j hj => cap_row p i hj
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    change _ ≤ deg p i*(size p i - deg p i) + _ at h
    nlinarith [inside p i hi]
  · rw [not_nonempty_iff_eq_empty] at hi
    simp [deg,hi,size]

lemma rev_sum (f : ι → ι → ℝ) :
    (∑ i, ∑ j ∈ N p i, f i j) = ∑ i, ∑ j ∈ N p i, f j i := by
  simp only [N,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [dist_comm]

lemma ratios : (∑ i, deg p i) ≤ ∑ i, ∑ j ∈ N p i, deg p j / deg p i := by
  have h : (∑ i, ∑ _j ∈ N p i, (2:ℝ)) ≤
      ∑ i, ∑ j ∈ N p i, (deg p j / deg p i + deg p i / deg p j) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j hj
    have hi : 0 < deg p i := by
      unfold deg; exact_mod_cast card_pos.mpr (show (N p i).Nonempty from ⟨j,hj⟩)
    have hj' : 0 < deg p j := by
      unfold deg; exact_mod_cast card_pos.mpr (show (N p j).Nonempty from ⟨i,(rev p).mp hj⟩)
    rw [div_add_div _ _ hi.ne' hj'.ne',le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (deg p i-deg p j)]
  simp only [sum_const,nsmul_eq_mul,← sum_mul,sum_add_distrib] at h
  rw [rev_sum p (fun i j => deg p i / deg p j)] at h
  change (∑ i, deg p i)*2 ≤ _ at h
  linarith

theorem count : 3*(∑ i, deg p i) ≤ 2*(∑ i, size p i) := by
  have h := sum_le_sum (s := univ) fun i _ => row p i
  rw [sum_add_distrib,← sum_div] at h
  linarith [ratios p]

def ceiling (r : ℝ) : ℝ :=
  if critical r then 0.01933 else if r ≤ 65/16 then 0.01345 else 0.01737

def cost (r : ℝ) := 0.058806231 + ceiling r

lemma cost_formula (r : ℝ) :
    cost r = 0.076176231 - (if r ≤ 65/16 then 0.00392 else 0) +
      (if critical r then 0.00588 else 0) := by
  unfold cost ceiling
  split_ifs with h h' <;> first | norm_num; done | linarith [h.2]

lemma cost_row (i : ι) : (∑ j ∈ others i, cost (dist (p i) (p j))) =
    (Fintype.card ι : ℝ)*0.076176231 - size p i*0.00392 + deg p i*0.00588 - 0.072256231 := by
  rw [eq_sub_iff_add_eq]
  have h : cost (dist (p i) (p i)) = 0.072256231 := by norm_num [cost,ceiling,critical]
  rw [← h,others,sum_erase_add _ _ (mem_univ i)]
  simp only [cost_formula,sum_add_distrib,sum_sub_distrib,← sum_filter,
    sum_const,nsmul_eq_mul,card_univ]
  rfl

lemma cost_twelve (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 12) :
    (∑ i, ∑ j ∈ others i, cost (dist (p i) (p j))) <
      0.94*((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have hl : (Fintype.card ι : ℝ) ≤ 12 := by exact_mod_cast (show Fintype.card ι ≤ 12 by omega)
  have hp : (0:ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
  calc
    _ ≤ ∑ i : ι, ∑ _j ∈ others i, (0.078136231:ℝ) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      unfold cost ceiling
      split_ifs <;> norm_num
    _ = (Fintype.card ι : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) * 0.078136231) := by
      simp only [sum_const,nsmul_eq_mul,others_card,card_univ]
    _ < _ := by nlinarith

lemma cost_total (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    (∑ i, ∑ j ∈ others i, cost (dist (p i) (p j))) <
      (0.99454)*((Fintype.card ι - 1 : ℕ) : ℝ) := by
  by_cases he : Fintype.card ι = 13
  · simp_rw [cost_row]
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,card_univ,← sum_mul,← sum_mul,he]
    norm_num
    linarith [count p]
  · have h := cost_twelve p hn (by omega)
    have hh : (0:ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by positivity
    linarith

def Estimate : Prop := ∀ r : ℝ, 0 < r → r ≤ 48 → circleCorrection r ≤ ceiling r

lemma expected_le (est : Estimate)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48) :
    (∫ u, trial p u ∂sample) ≤ ∑ i, ∑ j ∈ others i, cost (dist (p i) (p j)) := by
  rw [trial_integral]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j hj
  rw [correction_mean]
  exact add_le_add Fine.base (est _ (dist_pos.mpr (hp.ne ((mem_others i j).mp hj).symm)) (hd i j))

theorem expected (est : Estimate)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    (∫ u, trial p u ∂sample) < (0.99454)*((Fintype.card ι - 1 : ℕ) : ℝ) := by
  exact (expected_le p est hp hd).trans_lt (cost_total p hn hm)

theorem angles (est : Estimate)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.00546 < uniform.real (goodAngles p) := by
  have h := lower_by_bad_angles p hn hm
  have hpos : (0:ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
  have hw := h.trans_lt (expected p est hp hd hn hm)
  by_contra! he
  nlinarith

theorem fits (est : Estimate) (s : Finset ℂ)
    (h2 : 2 ≤ s.card) (hn : s.card ≤ 13) (hd : Small s) : Fits s := by
  let q : s → ℂ := fun i => i.val
  have hg := angles q est Subtype.val_injective
    (fun i j => hd i i.property j j.property)
    (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe])
  have he : (goodAngles q).Nonempty := by
    by_contra! h
    rw [h] at hg
    norm_num [MeasureTheory.Measure.real] at hg
  obtain ⟨t,b,hb⟩ := he
  exact ⟨rot t,b,rot_norm t,fun x hx => hb ⟨x,hx⟩⟩

theorem cover (est : Estimate) (s : Finset ℂ) (hn : s.card ≤ 13) :
    Covered s := global_of_local (fits est) s hn

end Inaba13.Wide
