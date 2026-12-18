import Inaba13.StrideFold

noncomputable section
namespace Inaba13.Stride
open Inaba13.Fixed
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000

section General

variable (δ : ℝ)

def meshSum (L Q q : ℕ) : ℝ :=
  ∑ i ∈ range (24*Q), envelopeMean (polarMid L Q q i) δ

theorem mesh_upper {L Q q : ℕ} {r : ℝ} (hp : 0 < Q)
    (h : ∀ i : ℕ, ∀ {t : ℝ}, t ∈ Set.Icc (tick Q i) (tick Q (i+1)) →
      ‖rot t * (r:ℂ) - polarMid L Q q i‖ ≤ δ) :
    circleCorrection r ≤ meshSum δ L Q q / (24*(Q:ℝ)) := by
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
  let C := envelopeMean (polarMid L Q q i) δ
  have hstep : tick Q (i+1) - tick Q i = 1/(24*(Q:ℝ)) := by
    unfold tick
    push_cast
    ring
  have hl : tick Q i ≤ tick Q (i+1) := sub_nonneg.mp (by rw [hstep]; positivity)
  have hcell (t : ℝ) (ht : t ∈ Set.Icc (tick Q i) (tick Q (i+1))) : f t ≤ C :=
    cell_le_envelope (h i ht)
  apply (intervalIntegral.integral_mono_on hl (hj i hi'') intervalIntegrable_const hcell).trans
  rw [intervalIntegral.integral_const,smul_eq_mul,hstep]
  unfold C
  exact le_of_eq (by ring)

def sampleMean (L Q q i : ℕ) := envelopeMean (polarMid L Q q i) δ
def sectorSum (L Q q : ℕ) := ∑ i ∈ range (2*Q), sampleMean δ L Q q i

variable {Q : ℕ} (L q : ℕ)

lemma sample_period (hQ : 0 < Q) (i : ℕ) :
    sampleMean δ L Q q (4*Q+i) = sampleMean δ L Q q i := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have ht : mid Q (4*Q+i) = 1/6 + mid Q i := by
    unfold mid; push_cast; field_simp; ring
  unfold sampleMean polarMid
  rw [ht,rot_add,mul_assoc]
  exact sixth.mean _ _

lemma sample_reflect (hQ : 0 < Q) {i : ℕ} (hi : i < 2*Q) :
    sampleMean δ L Q q (2*Q+(2*Q-1-i)) = sampleMean δ L Q q i := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have ht : mid Q (2*Q+(2*Q-1-i)) = 1/6 + -mid Q i := by
    unfold mid
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; field_simp; ring
  have hr (t : ℝ) : rot (-t) = conj (rot t) := by
    apply Complex.ext <;> simp only [rot,Complex.conj_re,Complex.conj_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,mul_neg,Real.cos_neg,Real.sin_neg]
  unfold sampleMean polarMid
  rw [ht,rot_add,mul_assoc,hr]
  refine (sixth.mean _ _).trans ?_
  simpa only [map_mul,Complex.conj_ofReal] using
    mirror.mean (rot (mid Q i) * ((((q:ℝ)+1/2)/L:ℝ):ℂ)) δ

lemma sectors_repeat (hQ : 0 < Q) (k : ℕ) :
    (∑ i ∈ range (k*(4*Q)), sampleMean δ L Q q i) =
      k * ∑ i ∈ range (4*Q), sampleMean δ L Q q i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,add_comm (k*(4*Q)),sum_range_add]
    simp_rw [sample_period δ L q hQ]
    rw [ih,Nat.cast_succ]; ring

/-- Exactly 1/12 of the samples are needed, including for odd values of Q. -/
theorem meshSum_sector (L Q q : ℕ) : meshSum δ L Q q = 12 * sectorSum δ L Q q := by
  by_cases hQ : Q = 0
  · simp [hQ,meshSum,sectorSum]
  have hp := Nat.pos_of_ne_zero hQ
  have hf : ∑ i ∈ range (2*Q), sampleMean δ L Q q (2*Q+i) = sectorSum δ L Q q := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun _ hi => sample_reflect δ L q hp (mem_range.mp hi)
  change (∑ i ∈ range (24*Q), sampleMean δ L Q q i) = _
  rw [show 24*Q = 6*(4*Q) by ring,sectors_repeat δ L q hp,
    show 4*Q = 2*Q+2*Q by ring,sum_range_add,hf]
  unfold sectorSum
  push_cast; ring


end General

namespace Block

variable {v : Block} {r : ℝ} {i : ℕ}

def Sums (v : Block) := ∀ i < v.n,
  sectorSum v.width v.L v.K (v.index i) ≤ 2*(v.K:ℝ)*((v.target:ℝ)/10000000)

theorem upper (hv : v.Fit) (hs : v.Sums)
    (hr : (v.p:ℝ)/v.L ≤ r) (hu : r ≤ (v.stop:ℝ)/v.L) :
    circleCorrection r ≤ v.target/10000000 := by
  obtain ⟨i,hi,hb⟩ := choose hv hr hu
  apply (mesh_upper v.width (L := v.L) (q := v.index i) hv.2.1
    (fun _ _ ht => displacement hv hi hb ht)).trans
  have hk : 0 < (v.K:ℝ) := by exact_mod_cast hv.2.1
  rw [div_le_iff₀ (by positivity),meshSum_sector]
  linarith only [hs i hi]

end Block

end Inaba13.Stride
