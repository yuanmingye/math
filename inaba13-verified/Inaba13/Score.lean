import Inaba13.Graph
import Inaba13.Lattice

/-! A pointwise version of the loss inequality. It includes the base term in
the ordered-pair score. Ties are deliberately resolved in the direction
that increases the score, so the deterministic proof has no null-set exceptions. -/
noncomputable section
namespace Inaba13
open Finset
open scoped Classical

def radial (x : ℂ) := x / (‖x‖ : ℂ)

def blocked (x v : ℂ) : Prop :=
  ∃ k, gap x = ‖x - lat k‖ ∧ 1 ≤ gap (radial (x - lat k) + v)

/-- x is the first point in coordinates of the packing, v the displacement
to the second point. The cutoff is 1 + 2*(2/75) in squared distance. -/
def score (x v : ℂ) : ℝ :=
  if gap (x + v) ≤ gap x then
    if 79 / 75 < gap x ^ 2 then 1
    else if 1 ≤ gap x ∧ blocked x v then 12 else 0
  else 0

theorem score_range (x v : ℂ) : 0 ≤ score x v ∧ score x v ≤ 12 := by
  unfold score
  split_ifs <;> norm_num

lemma blocked_add (x v : ℂ) (k : ℤ × ℤ) :
    blocked (x + lat k) v ↔ blocked x v := by
  unfold blocked
  rw [gap_add]
  constructor
  · rintro ⟨l,hl⟩
    use l-k
    rwa [show x - lat (l-k) = x + lat k - lat l by rw [lat_sub]; ring]
  · rintro ⟨l,hl⟩
    use l+k
    rwa [lat_add, add_sub_add_right_eq_sub]

lemma score_add (x v : ℂ) (k : ℤ × ℤ) : score (x + lat k) v = score x v := by
  unfold score
  simp only [add_right_comm x (lat k) v, gap_add, blocked_add]

variable {ι : Type*} [Fintype ι]

def NoShift (x : ι → ℂ) : Prop := ∀ t : ℂ, ∃ i, 1 ≤ gap (x i + t)

/-- A boundary point which is the only obstruction can be moved inside.
The choice of the inward displacement uses the worst of the other distances. -/
lemma find_blocker {x : ι → ℂ} (h : NoShift x) (hn : 2 ≤ Fintype.card ι)
    (i : ι) (hi : 1 ≤ gap (x i)) :
    ∃ j ∈ others i, blocked (x i) (x j - x i) := by
  obtain ⟨k,hk⟩ := nearest (x i)
  let e := radial (x i - lat k)
  have he : ‖e‖ = 1 := by
    have hp : 0 < ‖x i - lat k‖ := by linarith
    unfold e radial
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
  have ho : (others i).Nonempty := by rw [← card_pos, others_card]; omega
  let d (j : ι) := gap (e + (x j - x i))
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ d ho
  refine ⟨j,hj,k,hk,?_⟩
  change 1 ≤ d j
  by_contra! hlow
  let r := (1 + d j) / 2
  have hd : 0 ≤ d j := Metric.infDist_nonneg
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  let y : ℂ := (r:ℂ) * e
  obtain ⟨l,hl⟩ := h (y - x i)
  rw [show x l + (y - x i) = y + (x l - x i) by ring] at hl
  by_cases hli : l = i
  · subst l
    rw [sub_self,add_zero] at hl
    have hu := gap_le y 0
    rw [lat_zero,sub_zero, show ‖y‖ = r by
      unfold y; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,he,mul_one]] at hu
    linarith
  · have hb : gap (y + (x l - x i)) ≤ d l + dist (y + (x l - x i)) (e + (x l - x i)) :=
      Metric.infDist_le_infDist_add_dist
    have he' : dist y e = 1 - r := by
      rw [dist_eq_norm, show y - e = ((r-1:ℝ):ℂ)*e by unfold y; push_cast; ring,
        norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    rw [dist_add_right, he'] at hb
    have hl' := hmax l ((mem_others i l).mpr hli)
    unfold r at hb
    linarith

def totalScore (x : ι → ℂ) : ℝ := ∑ i, ∑ j ∈ others i, score (x i) (x j - x i)

theorem noShift_total {x : ι → ℂ} (h : NoShift x) (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ 13) : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ totalScore x := by
  obtain ⟨l,hl⟩ := h 0
  rw [add_zero] at hl
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ (fun i => gap (x i)) ⟨l,mem_univ _⟩
  have hi' : 1 ≤ gap (x i) := hl.trans (hmax _ (mem_univ _))
  have hrow (j : ι) : gap (x i + (x j - x i)) ≤ gap (x i) := by
    rw [add_sub_cancel]
    exact hmax _ (mem_univ _)
  unfold totalScore
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ j ∈ others i, score (x i) (x j - x i))
     (fun _ _ => sum_nonneg fun _ _ => (score_range _ _).1) hi)
  by_cases hfar : 79/75 < gap (x i)^2
  · simp only [score, if_pos (hrow _), if_pos hfar, sum_const, others_card,
      nsmul_eq_mul, mul_one, le_refl]
  · obtain ⟨j,hj,hb⟩ := find_blocker h hn i hi'
    have hb' : score (x i) (x j - x i) = 12 := by
      unfold score
      rw [if_pos (hrow j), if_neg hfar, if_pos ⟨hi',hb⟩]
    have ht := single_le_sum (f := fun j => score (x i) (x j - x i))
      (fun _ _ => (score_range _ _).1) hj
    simp only [hb'] at ht
    exact le_trans (by exact_mod_cast (show Fintype.card ι - 1 ≤ 12 by omega)) ht

end Inaba13
