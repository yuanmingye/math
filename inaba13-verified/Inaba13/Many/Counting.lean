import Inaba13.Many.Angles
import Inaba13.Discount

/-!
Every unordered pair touching at least one deep point contributes ≥1.
If there are k deep points, this gives k(25-k)/2. Choose just one
critical neighbour per nonisolated vertex. Each vertex participating
in its chosen double event can be credited five units simultaneously.
-/
noncomputable section
namespace Inaba13.Many
open MeasureTheory Finset Deep Wide
open scoped Classical
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

lemma far_range (a : ℂ) : 0 ≤ far a ∧ far a ≤ 1 := by
  unfold far
  split <;> norm_num

lemma one_pair (a b : ℂ) :
    far a + far b - far a*far b ≤ score a (b-a) + score b (a-b) := by
  have more {a b : ℂ} (h : gap a ≤ gap b) :
      far a + far b - far a*far b ≤ score a (b-a) + score b (a-b) := by
    have ha := (score_range a (b-a)).1
    have hb := (score_range b (a-b)).1
    by_cases hu : 79/75 < gap b ^ 2
    · have hm : score b (a-b) = 1 := by
        unfold score
        rw [add_sub_cancel, if_pos h, if_pos hu]
      have hf : far b = 1 := if_pos hu
      rw [hm,hf]
      linarith
    have hu' : ¬79/75 < gap a ^ 2 := fun he =>
      hu (he.trans_le (pow_le_pow_left₀ Metric.infDist_nonneg h 2))
    have hf : far b = 0 := if_neg hu
    have hg : far a = 0 := if_neg hu'
    rw [hf,hg]
    linarith
  rcases le_total (gap a) (gap b) with h|h
  · exact more h
  · linarith [more h]

def points (x : ι → ℂ) := ∑ i, far (x i)

lemma pair_sum (x : ι → ℂ) (hn : Fintype.card ι = 13) :
    25 * points x - (points x)^2 ≤ 2 * totalScore x := by
  let w := fun i j => if j = i then (0:ℝ) else score (x i) (x j-x i)
  have row (i : ι) : ∑ j, w i j = ∑ j ∈ others i, score (x i) (x j-x i) := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hg : w i i = 0 := by simp [w]
    rw [hg,add_zero]
    exact sum_congr rfl (fun j hj => if_neg (mem_erase.mp hj).1)
  have full : ∑ i, ∑ j, w i j = totalScore x := sum_congr rfl (fun i _ => row i)
  have flip : ∑ i, ∑ j, w j i = totalScore x := by rw [sum_comm]; exact full
  have bound (i j : ι) :
      far (x i) + far (x j) - far (x i)*far (x j) - (if j=i then far (x i) else 0)
      ≤ w i j + w j i := by
    by_cases h : j=i
    · subst j
      simp only [w,if_true,far]
      split <;> norm_num
    simp only [w,if_neg h,if_neg (Ne.symm h),sub_zero]
    exact one_pair _ _
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => bound i j
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,hn,sum_ite_eq',mem_univ,if_true,← mul_sum,← sum_mul] at h
  norm_num at h
  unfold points
  linarith only [h,full,flip]

lemma points_le (x : ι → ℂ) (hn : Fintype.card ι = 13) : points x ≤ 13 := by
  have h := sum_le_sum (s := univ) fun i _ => (far_range (x i)).2
  simpa [points,hn] using h

lemma points_ge (x : ι → ℂ) {i j : ι} (h : i ≠ j)
    (hi : 79/75 < gap (x i)^2) (hj : 79/75 < gap (x j)^2) : 2 ≤ points x := by
  have hji : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have hsum := single_le_sum (f := fun l => far (x l)) (fun l _ => (far_range _).1) hji
  unfold points
  rw [← sum_erase_add _ _ (mem_univ i)]
  have h₁ : far (x i) = 1 := if_pos hi
  have h₂ : far (x j) = 1 := if_pos hj
  linarith

lemma surplus (x : ι → ℂ) (hn : Fintype.card ι = 13) (h : 2 ≤ points x) :
    12 + 5*points x ≤ totalScore x := by
  have hk := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (points_le x hn))
  linarith only [hk,pair_sum x hn]

variable (p : ι → ℂ)

/-- One deterministic choice per nonisolated vertex; no extra random variable. -/
def active (i : ι) : ℝ := if (N p i).Nonempty then 1 else 0

def mark (i : ι) (u : Ω) : ℝ :=
  if h : (N p i).Nonempty then
    dark (place u (p i)) (place u (p (Classical.choose h))) else 0

lemma mark_int (i : ι) : Integrable (mark p i) sample := by
  unfold mark
  by_cases hi : (N p i).Nonempty
  · simp only [dif_pos hi]
    exact dark_int (place_cont _).measurable (place_cont _).measurable
  simp only [dif_neg hi]
  exact integrable_const _

lemma mark_mean (i : ι) :
    0.0016308 * active p i ≤ ∫ u, mark p i u ∂sample := by
  unfold active mark
  by_cases hi : (N p i).Nonempty
  · simp only [dif_pos hi,if_pos hi,mul_one]
    apply Four.both
    exact (adj p).mp (Classical.choose_spec hi)
  simp [hi]

lemma mark_le (i : ι) (u : Ω) :
    mark p i u ≤ far (place u (p i)) := by
  unfold mark dark far
  split_ifs <;> first | norm_num; done | grind

lemma mark_witness (i : ι) (u : Ω) (h : mark p i u ≠ 0) :
    2 ≤ points (fun j => place u (p j)) := by
  unfold mark dark at h
  split at h
  · next hi =>
    have hb := (adj p).mp (Classical.choose_spec hi)
    have hne : i ≠ Classical.choose hi := by
      intro he
      rw [← he,dist_self] at hb
      norm_num [critical] at hb
    split at h
    · next h₂ => exact points_ge _ hne h₂.1 h₂.2
    contradiction
  contradiction

theorem simultaneous (hn : Fintype.card ι = 13) (u : Ω) :
    Deep.cap p u + 5 * (∑ i, mark p i u) ≤ trial p u := by
  by_cases h : ∀ i, mark p i u = 0
  · simp only [h,sum_const_zero,mul_zero,add_zero]
    exact min_le_left _ _
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hc : Deep.cap p u ≤ 12 := by
    unfold Deep.cap
    rw [hn]
    exact min_le_right _ _
  have hi' : 12 + 5 * points (fun i => place u (p i)) ≤ trial p u :=
    surplus _ hn (mark_witness p i u hi)
  have hh : (∑ i, mark p i u) ≤ points (fun i => place u (p i)) :=
    sum_le_sum (fun i _ => mark_le p i u)
  linarith only [hc,hi',hh]

theorem refund (hn : Fintype.card ι = 13) :
    (∫ u, Deep.cap p u ∂sample) + 0.008154*(∑ i, active p i) ≤
      ∫ u, trial p u ∂sample := by
  have hi (i : ι) (_ : i ∈ univ) := mark_int p i
  have hj := integrable_finset_sum univ hi
  have h := integral_mono ((Deep.cap_int p).add (hj.const_mul 5)) (trial_integrable p)
    (simultaneous p hn)
  rw [integral_add' (Deep.cap_int p) (hj.const_mul 5),integral_const_mul,
    integral_finset_sum univ hi] at h
  have hs := sum_le_sum (s := univ) fun i _ => mark_mean p i
  rw [← mul_sum] at hs
  linarith only [h,hs]

/-- The unused room in a row with no critical neighbour pays for the
missing two-point estimate there. Take b=1 in general, b=2 when every
point has a second near point. -/
lemma row_bound {b : ℝ} (h : ∀ i, b ≤ Wide.size p i) (i : ι) :
    deg p i/2 + (∑ j ∈ N p i, deg p j / deg p i) + b ≤
      Wide.size p i + b * active p i := by
  by_cases hi : (N p i).Nonempty
  · simp only [active,if_pos hi,mul_one]
    exact add_le_add_right (Wide.row p i) _
  have he := not_nonempty_iff_eq_empty.mp hi
  simpa [active,hi,deg,he] using h i

theorem degree_bound {b : ℝ} (h : ∀ i, b ≤ Wide.size p i) :
    3 * (∑ i, deg p i) + 2 * (Fintype.card ι:ℝ) * b ≤
    2 * (∑ i, Wide.size p i) + 2 * b * (∑ i, active p i) := by
  have ht := sum_le_sum (s := univ) fun i _ => row_bound p h i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_div,sum_const,nsmul_eq_mul,card_univ,← mul_sum] at ht
  linarith only [ht,ratios p]

theorem main_bound (est : Estimate)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : Fintype.card ι = 13) {b : ℝ} (hb : b ≤ 2) (h : ∀ i, b ≤ Wide.size p i) :
    (∫ u, Deep.cap p u ∂sample) ≤ 11.934452036 - 0.00392 * 13 * b := by
  have hu := expected_le p est hp hd
  simp_rw [cost_row] at hu
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,card_univ,← sum_mul,← sum_mul,hn] at hu
  have hz : 0 ≤ ∑ i, active p i := by
    apply sum_nonneg
    intro i _
    unfold active
    split <;> norm_num
  have hc := degree_bound p h
  rw [hn] at hc
  norm_num at hu hc
  linarith only [hu,hc,hz,mul_le_mul_of_nonneg_right hb hz,refund p hn]

theorem mean (est : Estimate)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    (∫ u, Deep.cap p u ∂sample) < 0.99029101 * ((Fintype.card ι-1 : ℕ):ℝ) := by
  by_cases he : Fintype.card ι = 13
  · have h (i : ι) : 1 ≤ Wide.size p i := by
      unfold Wide.size
      exact_mod_cast card_pos.mpr (show (M p i).Nonempty from ⟨i,core p i⟩)
    refine (main_bound p est hp hd he (by norm_num : (1:ℝ) ≤ 2) h).trans_lt ?_
    norm_num [he]
  · have hu := (Deep.cap_le p).trans (expected_le p est hp hd)
    have hs := cost_twelve p hn (by omega)
    have hp' : 0 < ((Fintype.card ι-1 : ℕ):ℝ) := by
      exact_mod_cast (show 0 < Fintype.card ι-1 by omega)
    exact (hu.trans_lt hs).trans (mul_lt_mul_of_pos_right (by norm_num) hp')

theorem near_mean (est : Estimate)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : Fintype.card ι = 13) (hne : ∀ i, ∃ j, i ≠ j ∧ dist (p i) (p j) < 4) :
    (∫ u, Deep.cap p u ∂sample) < 0.9860444 * ((Fintype.card ι-1 : ℕ):ℝ) := by
  have h (i : ι) : 2 ≤ Wide.size p i := by
    obtain ⟨j,hij,hj⟩ := hne i
    have hm : ({i,j} : Finset ι) ⊆ M p i := by
      refine insert_subset (core p i) (singleton_subset_iff.mpr ?_)
      exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
    have hcast : 2 ≤ (M p i).card := by simpa [hij] using card_le_card hm
    unfold Wide.size
    exact_mod_cast hcast
  refine (main_bound p est hp hd hn le_rfl h).trans_lt ?_
  norm_num [hn]

end Inaba13.Many
