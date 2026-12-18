import Inaba13.Paired

noncomputable section
namespace Inaba13.Short
open MeasureTheory Finset
open scoped Classical

lemma opposite (L Q q i : ℕ) (hQ : 0 < Q) :
    polarMid L Q q (12*Q+i) = -polarMid L Q q i := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have he : mid Q (12*Q+i) = mid Q i + 1/2 := by
    unfold mid; push_cast; field_simp; ring
  have hr : rot (1/2) = -1 := by
    rw [rot,show 2*Real.pi*(1/2) = Real.pi by ring,Complex.exp_pi_mul_I]
  rw [polarMid,polarMid,he,rot_add,hr,mul_neg_one,neg_mul]

lemma polar_small {L q : ℕ} (hL : 65536 ≤ L) (hl : 128 ≤ q) (hu : q < 512)
    (Q i : ℕ) : Small (polarMid L Q q i) (radiusErr L) := by
  have hL' : (65536:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (128:ℝ) ≤ q := by exact_mod_cast hl
  have hu' : (q:ℝ) + 1 ≤ 512 := by exact_mod_cast Nat.succ_le_of_lt hu
  have hp : 0 < (L:ℝ) := by linarith
  have hm : ‖polarMid L Q q i‖ = ((q:ℝ)+1/2)/L := by
    rw [polarMid,norm_mul,rot_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  unfold radiusErr
  constructor
  · rw [hm]; positivity
  · rw [hm,div_le_iff₀ hp]; linarith
  · positivity
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [hm]; field_simp; linarith

/-- A single inequality discharges the first 1,152 rows of radius cells. -/
theorem ring {L : ℕ} (hL : 65536 ≤ L) : RingBounds L 128 512 0 := by
  intro q hl hu
  simp only [Nat.cast_zero,zero_div,mul_zero]
  unfold meshSum
  rw [show 24*512 = 12*512 + 12*512 by decide,sum_range_add,← sum_add_distrib]
  apply sum_nonpos
  intro i _
  rw [opposite L 512 q i (by decide)]
  exact mean_pair (polar_small hL hl hu 512 i)

end Inaba13.Short

namespace Inaba13

theorem first_three :
    RingBounds 1048576 128 512 0 ∧ RingBounds 262144 128 512 0 ∧
    RingBounds 65536 128 512 0 :=
  ⟨Short.ring (by decide),Short.ring (by decide),Short.ring (by decide)⟩

def RemainingBounds : Prop :=
  RingBounds 16384 128 512 0 ∧
  RingBounds 4096 128 256 84690 ∧
  RingBounds 2048 128 4032 127923 ∧
  RingBounds 8192 16128 16640 192696 ∧
  RingBounds 2048 4160 98304 114672

theorem table_iff_remaining : TableBounds ↔ RemainingBounds :=
  ⟨fun h => h.2.2.2,fun h => ⟨first_three.1,first_three.2.1,first_three.2.2,h⟩⟩

end Inaba13
