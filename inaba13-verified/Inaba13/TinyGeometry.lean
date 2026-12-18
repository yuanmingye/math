import Inaba13.Strip

/-! Very close pairs. A positive correction requires two nearest lattice
indices from the four corners of the cell. Each ordered choice confines
the first point to one of sixteen thin strips. -/
noncomputable section
namespace Inaba13
open MeasureTheory Finset

def corners : Finset (ℤ × ℤ) := ({0,1} : Finset ℤ) ×ˢ ({0,1} : Finset ℤ)

lemma corner_mem {a b : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    {k : ℤ × ℤ} (h : ‖chart a b - lat k‖ < 1.5) : k ∈ corners := by
  have hu : (2*(a-k.1)+(b-k.2))^2 + 3*(b-k.2)^2 < (1.5:ℝ)^2 := by
    have he : ‖chart a b-lat k‖^2 = (2*(a-k.1)+(b-k.2))^2 + 3*(b-k.2)^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [lat,chart,Complex.sub_re,Complex.sub_im]
      nlinarith only [congrArg (fun x : ℝ => x*(b-k.2)^2)
        (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]
    rw [← he]
    nlinarith [norm_nonneg (chart a b - lat k)]
  have hi {x : ℝ} {m : ℤ} (hx : x ∈ Set.Ioc (0:ℝ) 1) (hu : (x-m)^2 < 1) :
      m ∈ ({0,1} : Finset ℤ) := by
    have hl : (-1:ℝ) < m := by nlinarith [hx.1]
    have hr : (m:ℝ) < 2 := by nlinarith [hx.2]
    have hl' : (-1:ℤ) < m := by exact_mod_cast hl
    have hr' : m < 2 := by exact_mod_cast hr
    simp only [mem_insert,mem_singleton]
    omega
  exact mem_product.mpr ⟨hi ha (by nlinarith [sq_nonneg (a-k.1+2*(b-k.2))]),
    hi hb (by nlinarith [sq_nonneg (2*(a-k.1)+(b-k.2))])⟩

/-- When the same lattice index wins twice, the radial condition is essential. -/
private lemma radial_diff {z v : ℂ} (hz : 1 ≤ ‖z‖) (hz' : ‖z‖ ≤ 1.03)
    (hr : 1 ≤ ‖radial z + v‖) (hv : ‖v‖ ≤ 1/8192) : diffSq z v ≤ 2*‖v‖/15500 := by
  have hne : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have he : ‖radial z‖ = 1 := by
    unfold radial
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (by linarith)]
  have hf (e : ℂ) (s : ℝ) : ‖(s:ℂ)*e+v‖^2 =
      s * ‖e+v‖^2 + (s^2-s)*‖e‖^2 + (1-s)*‖v‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have h := hf (radial z) ‖z‖
  rw [show (‖z‖:ℂ)*radial z = z by unfold radial; exact mul_div_cancel₀ _ hne,he] at h
  have hs : 1 ≤ ‖radial z + v‖^2 := by nlinarith
  have hq : ‖v‖^2 ≤ (1/8192)*‖v‖ := by nlinarith [norm_nonneg v]
  unfold diffSq
  nlinarith only [h,mul_le_mul_of_nonneg_left hs (norm_nonneg z),
    mul_le_mul_of_nonneg_right hz' (sq_nonneg ‖v‖), hq,norm_nonneg v]

private lemma off_diag {x v : ℂ} {k l : ℤ × ℤ} (hkl : k ≠ l)
    (hv : ‖v‖ ≤ 1/8192) (hk : gap x = ‖x-lat k‖)
    (hl : ‖x+v-lat l‖ ≤ gap x) (h : gap x ≤ 1.03) :
    1.99 ≤ ‖lat k + v - lat l‖ ∧
    diffSq (x-lat k) (lat k+v-lat l) ≤ 2*‖lat k+v-lat l‖/15500 := by
  have hm := lat_separated hkl
  rw [dist_eq_norm] at hm
  have ht := norm_sub_le (lat k+v-lat l) v
  rw [show lat k+v-lat l-v = lat k-lat l by ring] at ht
  have hw : 1.99 ≤ ‖lat k+v-lat l‖ := by linarith
  have hh := norm_sub_le (x+v-lat l) v
  rw [show x+v-lat l-v = x-lat l by ring] at hh
  have hsub : gap x - ‖x+v-lat l‖ ≤ 1/8192 := by linarith [gap_le x l]
  have hsum : gap x + ‖x+v-lat l‖ ≤ 2.06 := by linarith
  refine ⟨hw,?_⟩
  unfold diffSq
  rw [show x-lat k+(lat k+v-lat l) = x+v-lat l by ring, ← hk]
  nlinarith only [hw, mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hl), hsub]

def bands (v : ℂ) : Set (ℝ × ℝ) :=
  ⋃ k ∈ corners, ⋃ l ∈ corners, strip (lat k) (lat k+v-lat l)

lemma bands_measurable (v : ℂ) : MeasurableSet (bands v) :=
  corners.measurableSet_biUnion fun _ _ => corners.measurableSet_biUnion fun _ _ =>
    strip_measurable _ _

lemma bands_bound {v : ℂ} (hp : 0 < ‖v‖) (hv : ‖v‖ ≤ 1/8192) :
    square.real (bands v) ≤ 16/15500 := by
  have hh (k l : ℤ × ℤ) : 0 < ‖lat k+v-lat l‖ := by
    by_cases he : k = l
    · simpa [he] using hp
    · have hm := lat_separated he
      rw [dist_eq_norm] at hm
      have ht := norm_sub_le (lat k+v-lat l) v
      rw [show lat k+v-lat l-v = lat k-lat l by ring] at ht
      linarith
  unfold bands
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ corners, ∑ _l ∈ corners, (1:ℝ)/15500 := by
      apply sum_le_sum
      intro k _
      apply (measureReal_biUnion_finset_le _ _).trans
      exact sum_le_sum fun l _ => strip_area _ _ (hh k l)
    _ = _ := by norm_num [sum_const,corners]

lemma positive_in_bands {a b : ℝ} {v : ℂ} (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) (hv : ‖v‖ ≤ 1/8192)
    (h : far (chart a b) < score (chart a b) v) : (a,b) ∈ bands v := by
  let x := chart a b
  have hpos : gap (x+v) ≤ gap x ∧ ¬ 79/75 < gap x^2 ∧ 1 ≤ gap x ∧ blocked x v := by
    change far x < score x v at h
    unfold far score at h
    split_ifs at h <;> first | linarith | tauto
  obtain ⟨hc, hs, hd, k, hk, he⟩ := hpos
  have hbound : gap x ≤ 1.03 := by nlinarith
  obtain ⟨l,hl⟩ := nearest (x+v)
  have hkm := corner_mem (k := k) ha hb (by change ‖x-lat k‖ < 1.5; linarith)
  have hlm := corner_mem (k := l) ha hb (by
    change ‖x-lat l‖ < 1.5
    have ht := norm_sub_le (x+v-lat l) v
    rw [show x+v-lat l-v = x-lat l by ring] at ht
    linarith)
  apply Set.mem_iUnion.mpr
  refine ⟨k,Set.mem_iUnion.mpr ⟨hkm,Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨hlm,?_⟩⟩⟩⟩
  change diffSq (x-lat k) (lat k+v-lat l) ∈ Set.Icc 0 (2*‖lat k+v-lat l‖/15500)
  constructor
  · unfold diffSq
    rw [show x-lat k+(lat k+v-lat l) = x+v-lat l by ring, ← hk, ← hl]
    nlinarith [show 0 ≤ gap (x+v) from Metric.infDist_nonneg]
  · by_cases e : k = l
    · rw [e,add_sub_cancel_left,← e]
      have hh := gap_le (radial (x-lat k)+v) 0
      rw [lat_zero,sub_zero] at hh
      exact radial_diff (by linarith) (by linarith) (he.trans hh) hv
    · exact (off_diag e hv hk (by linarith) hbound).2

end Inaba13
