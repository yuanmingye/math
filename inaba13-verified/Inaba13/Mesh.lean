import Inaba13.Envelope

/-! Cover all radii and all rotations by finitely many displacement disks.
The angular grid is uniform in turns. There are 24Q bins for a group of
annuli with outer radius Q/L. -/
noncomputable section
namespace Inaba13
open MeasureTheory Finset

def tick (Q i : ℕ) : ℝ := (i:ℝ)/(24*(Q:ℝ))
def mid (Q i : ℕ) : ℝ := ((i:ℝ)+1/2)/(24*(Q:ℝ))
def polarMid (L Q q i : ℕ) : ℂ := rot (mid Q i) * ((((q:ℝ)+1/2)/(L:ℝ) : ℝ):ℂ)
def radiusErr (L : ℕ) : ℝ := 3/(4*(L:ℝ))

private lemma rot_diff {s t : ℝ} (h : |t-s| ≤ 1/48) :
    ‖rot t - rot s‖ ≤ 12*|t-s| := by
  let z : ℂ := (((2*Real.pi*(t-s):ℝ):ℂ)*Complex.I)
  have hz : ‖z‖ ≤ 8*|t-s| := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have h2 := Complex.norm_exp_sub_one_sub_id_le hz1
  have h3 := norm_add_le (Complex.exp z-1-z) z
  rw [sub_add_cancel] at h3
  have he : rot t - rot s = (Complex.exp z - 1) * rot s := by
    rw [sub_mul,one_mul,show Complex.exp z = rot (t-s) from rfl,← rot_add,sub_add_cancel]
  rw [he,norm_mul,rot_norm,mul_one]
  nlinarith [norm_nonneg z,show ‖z‖ ≤ 1/2 by linarith]

lemma displacement_bound {L Q q i : ℕ} (hL : 0 < L) (hq : q < Q)
    {r t : ℝ} (hr : (q:ℝ)/L ≤ r) (hr' : r ≤ ((q:ℝ)+1)/L)
    (ht : t ∈ Set.Icc (tick Q i) (tick Q (i+1))) :
    ‖rot t * (r:ℂ) - polarMid L Q q i‖ ≤ radiusErr L := by
  have l : (0:ℝ) < L := by exact_mod_cast hL
  have u : (q:ℝ)+1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have h1 : (1:ℝ) ≤ (Q:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) q)]
  have p : (0:ℝ) < Q := by linarith
  have hstep : |t - mid Q i| ≤ 1/(48*(Q:ℝ)) := by
    rcases ht with ⟨ht1,ht2⟩
    unfold tick at ht1 ht2
    push_cast at ht2
    unfold mid
    apply abs_le.mpr
    constructor <;> field_simp at ht1 ht2 ⊢ <;> linarith
  have hsmall : 1/(48*(Q:ℝ)) ≤ 1/48 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  let m := ((q:ℝ)+1/2)/(L:ℝ)
  have hrad : |r-m| ≤ 1/(2*(L:ℝ)) := by
    unfold m
    apply abs_le.mpr
    constructor <;> field_simp at hr hr' ⊢ <;> linarith
  have hm : 0 ≤ m := by unfold m; positivity
  have hm' : m ≤ (Q:ℝ)/L := by
    unfold m
    exact div_le_div_of_nonneg_right (by linarith) l.le
  have hrot : ‖rot t-rot (mid Q i)‖ ≤ 12*(1/(48*(Q:ℝ))) :=
    (rot_diff (hstep.trans hsmall)).trans (by gcongr)
  have he : rot t * (r:ℂ) - polarMid L Q q i =
      rot t * ((r-m:ℝ):ℂ) + (rot t-rot (mid Q i))*(m:ℂ) := by
    change rot t * (r:ℂ) - rot (mid Q i) * (m:ℂ) = _
    rw [Complex.ofReal_sub]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,rot_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_of_nonneg hm]
  apply (add_le_add hrad (mul_le_mul hrot hm' hm (by positivity))).trans
  unfold radiusErr
  field_simp
  linarith

/-- Sum of *upper* cell integrals. The target value is multiplied by 24Q
in the finite enclosures below to avoid division in the predicate. -/
def meshSum (L Q q : ℕ) : ℝ :=
  ∑ i ∈ range (24*Q), envelopeMean (polarMid L Q q i) (radiusErr L)

theorem mesh_upper {L Q q : ℕ} (hL : 0 < L) (hq : q < Q)
    {r : ℝ} (hr : (q:ℝ)/L ≤ r) (hr' : r ≤ ((q:ℝ)+1)/L) :
    circleCorrection r ≤ meshSum L Q q / (24*(Q:ℝ)) := by
  have hp : 0 < Q := by omega
  have p : (0:ℝ) < Q := by exact_mod_cast hp
  let f (t : ℝ) := cellCorrection (rot t * (r:ℂ))
  have hi : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    change Integrable f uniform
    unfold f
    simp_rw [cellCorrection_eq]
    exact (cellMean_integrable r).sub (integrable_const _)
  have ha (i : ℕ) (h : i ≤ 24*Q) : tick Q i ∈ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact ⟨by unfold tick; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩
  have hj (i : ℕ) (h : i < 24*Q) : IntervalIntegrable f volume (tick Q i) (tick Q (i+1)) :=
    hi.mono_set (Set.uIcc_subset_uIcc (ha i h.le) (ha _ h))
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := tick Q) hj
  rw [show tick Q 0 = 0 by simp [tick],
      show tick Q (24*Q) = 1 by unfold tick; push_cast; field_simp] at hs
  change (∫ t, f t ∂uniform) ≤ _
  unfold uniform meshSum
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← hs,Finset.sum_div]
  apply sum_le_sum
  intro i hi'
  have hi'' := mem_range.mp hi'
  let C := envelopeMean (polarMid L Q q i) (radiusErr L)
  have hstep : tick Q (i+1) - tick Q i = 1/(24*(Q:ℝ)) := by
    unfold tick
    push_cast
    ring
  have hl : tick Q i ≤ tick Q (i+1) := sub_nonneg.mp (by rw [hstep]; positivity)
  have hcell (t : ℝ) (ht : t ∈ Set.Icc (tick Q i) (tick Q (i+1))) : f t ≤ C :=
    cell_le_envelope (displacement_bound hL hq hr hr' ht)
  apply (intervalIntegral.integral_mono_on hl (hj i hi'') intervalIntegrable_const hcell).trans
  rw [intervalIntegral.integral_const,smul_eq_mul,hstep]
  unfold C
  exact le_of_eq (by ring)

end Inaba13
