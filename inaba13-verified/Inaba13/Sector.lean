import Inaba13.Symmetry
import Inaba13.Rounding

noncomputable section
namespace Inaba13
open MeasureTheory Finset
open scoped Classical ComplexConjugate

def sampleMean (L Q q i : ℕ) := envelopeMean (polarMid L Q q i) (radiusErr L)
def sectorSum (L Q q : ℕ) := ∑ i ∈ range (2*Q), sampleMean L Q q i

variable {Q : ℕ} (L q : ℕ)

lemma sample_period (hQ : 0 < Q) (i : ℕ) :
    sampleMean L Q q (4*Q+i) = sampleMean L Q q i := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have ht : mid Q (4*Q+i) = 1/6 + mid Q i := by
    unfold mid; push_cast; field_simp; ring
  unfold sampleMean polarMid
  rw [ht,rot_add,mul_assoc]
  exact sixth.mean _ _

lemma sample_reflect (hQ : 0 < Q) {i : ℕ} (hi : i < 2*Q) :
    sampleMean L Q q (2*Q+(2*Q-1-i)) = sampleMean L Q q i := by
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
    mirror.mean (rot (mid Q i) * ((((q:ℝ)+1/2)/L:ℝ):ℂ)) (radiusErr L)

lemma sectors_repeat (hQ : 0 < Q) (k : ℕ) :
    (∑ i ∈ range (k*(4*Q)), sampleMean L Q q i) =
      k * ∑ i ∈ range (4*Q), sampleMean L Q q i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,add_comm (k*(4*Q)),sum_range_add]
    simp_rw [sample_period L q hQ]
    rw [ih,Nat.cast_succ]; ring

/-- Exactly 1/12 of the samples are needed, including for odd values of Q. -/
theorem meshSum_sector (L Q q : ℕ) : meshSum L Q q = 12 * sectorSum L Q q := by
  by_cases hQ : Q = 0
  · simp [hQ,meshSum,sectorSum]
  have hp := Nat.pos_of_ne_zero hQ
  have hf : ∑ i ∈ range (2*Q), sampleMean L Q q (2*Q+i) = sectorSum L Q q := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun _ hi => sample_reflect L q hp (mem_range.mp hi)
  change (∑ i ∈ range (24*Q), sampleMean L Q q i) = _
  rw [show 24*Q = 6*(4*Q) by ring,sectors_repeat L q hp,
    show 4*Q = 2*Q+2*Q by ring,sum_range_add,hf]
  unfold sectorSum
  push_cast; ring

def SectorBounds (L p Q m : ℕ) : Prop :=
  ∀ q : ℕ, p ≤ q → q < Q → sectorSum L Q q ≤ 2*(Q:ℝ)*((m:ℝ)/10000000)

theorem ring_iff_sector (L p Q m : ℕ) : RingBounds L p Q m ↔ SectorBounds L p Q m := by
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  rw [meshSum_sector]
  constructor <;> intro h <;> linarith

theorem certify_sector {L p Q m : ℕ} (hL : 0 < L)
    (locations : ℕ → ℕ → ℤ × ℤ) (weights : ℕ → ℕ → ℤ)
    (hs : ∀ q, p ≤ q → q < Q → ∀ i, i < 2*Q →
      Snaps L (polarMid L Q q i) (locations q i))
    (hi : ∀ q, p ≤ q → q < Q → ∀ i, i < 2*Q →
      envelopeMean (snap L (locations q i)) (tolerance L) ≤ (weights q i:ℝ)/10000000)
    (hw : ∀ q, p ≤ q → q < Q →
      (∑ i ∈ range (2*Q), weights q i) ≤ 2*(Q:ℤ)*(m:ℤ)) :
    RingBounds L p Q m := by
  rw [ring_iff_sector]
  intro q hp hq
  calc
    sectorSum L Q q ≤ ∑ i ∈ range (2*Q), (weights q i:ℝ)/10000000 := by
      exact sum_le_sum fun i hit => (round_mean hL (hs q hp hq i (mem_range.mp hit))).trans
        (hi q hp hq i (mem_range.mp hit))
    _ ≤ _ := by
      rw [← Finset.sum_div,← Int.cast_sum,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast hw q hp hq

end Inaba13
