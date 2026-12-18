import Inaba13.ConeCheck
import Inaba13.ConeIntegral

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000

def tval (a : ℤ) : ℝ := (a:ℝ)/16384
def weight (w : ℤ) : ℝ := (w:ℝ)/1000000
def eps : ℝ := 1/(16384:ℝ)^3

variable {a b m w : ℤ} {t : ℝ}

lemma limits (ha : -D ≤ a) (hab : a ≤ b) (hb : b ≤ D) : Interval (tval a) (tval b) := by
  have ha' : -(16384:ℝ) ≤ a := by unfold D at ha; exact_mod_cast ha
  have hb' : (b:ℝ) ≤ 16384 := by unfold D at hb; exact_mod_cast hb
  have he : (a:ℝ) ≤ b := by exact_mod_cast hab
  constructor <;> unfold tval <;> linarith

lemma t_range (ht : t ∈ Set.Icc (tval a) (tval b)) :
    (a:ℝ) ≤ 16384*t ∧ 16384*t ≤ (b:ℝ) := by
  unfold tval at ht
  constructor <;> linarith [ht.1,ht.2]

lemma big_bound (ht : t ∈ Set.Icc (tval a) (tval b)) :
    (16384*t)^2 ≤ (big a b:ℝ) := by
  obtain ⟨ha,hb⟩ := t_range ht
  unfold big
  push_cast
  rcases le_total (16384*t) 0 with h|h
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

lemma small_bound (ht : t ∈ Set.Icc (tval a) (tval b)) :
    (small a b:ℝ) ≤ (16384*t)^2 := by
  obtain ⟨ha,hb⟩ := t_range ht
  unfold small
  split
  · simp [sq_nonneg]
  · next h =>
    have he : (0:ℝ) < (a:ℝ)*b := by exact_mod_cast lt_of_not_ge h
    push_cast
    rcases mul_pos_iff.mp he with ⟨hp,_⟩|⟨_,hp⟩
    · exact min_le_of_left_le (by nlinarith)
    · exact min_le_of_right_le (by nlinarith)

lemma small_nn (a b : ℤ) : (0:ℝ) ≤ (small a b:ℝ) := by
  unfold small
  split <;> push_cast <;> positivity

lemma big_nn (a b : ℤ) : (0:ℝ) ≤ (big a b:ℝ) := by
  unfold big
  push_cast
  exact le_max_of_le_left (sq_nonneg _)

lemma g_lower (ht : t ∈ Set.Icc (tval a) (tval b)) :
    3*16384^2/(lowDen a b:ℝ) ≤ g t := by
  have hp := big_nn a b
  unfold g lowDen D
  push_cast
  field_simp
  linarith only [big_bound ht]

lemma g_upper (ht : t ∈ Set.Icc (tval a) (tval b)) :
    g t ≤ 3*16384^2/(hiDen a b:ℝ) := by
  have hp := small_nn a b
  unfold g hiDen D
  push_cast
  field_simp
  linarith only [small_bound ht]

lemma g_mid (a b : ℤ) :
    g ((tval a + tval b)/2) = 12*16384^2/(midDen a b:ℝ) := by
  unfold g tval midDen D
  push_cast
  field_simp
  ring

lemma low_pos (a b : ℤ) : 0 < (lowDen a b:ℝ) := by
  have := big_nn a b
  unfold lowDen D
  push_cast
  positivity

lemma hi_pos (a b : ℤ) : 0 < (hiDen a b:ℝ) := by
  have := small_nn a b
  unfold hiDen D
  push_cast
  positivity

lemma mid_pos (a b : ℤ) : 0 < (midDen a b:ℝ) := by
  unfold midDen D
  push_cast
  positivity

lemma basic_ok (hk : basic a b w) (ht : t ∈ Set.Icc (tval a) (tval b)) :
    1/2 + 6*(Area.cap t-g t) ≤ weight w := by
  unfold weight
  rcases hk with h|h
  · have h₁ : 12*1000000*(big a b:ℝ) ≤ (2*(w:ℝ)-1000000)*lowDen a b := by
      unfold N at h; exact_mod_cast h
    have h₂ : 1/2 + 6*(1-3*16384^2/(lowDen a b:ℝ)) ≤ (w:ℝ)/1000000 := by
      have := low_pos a b
      field_simp
      unfold lowDen D at h₁ ⊢
      push_cast at h₁ ⊢
      linarith only [h₁]
    linarith only [h₂,g_lower ht,show Area.cap t ≤ 1 from min_le_left ..]
  · have h₁ : 48*1000000*3*16384^2 ≤ 75*(2*(w:ℝ)-1000000)*hiDen a b := by
      unfold N D at h; exact_mod_cast h
    have h₂ : 1/2 + 6*(4/75)*(3*16384^2/(hiDen a b:ℝ)) ≤ (w:ℝ)/1000000 := by
      have := hi_pos a b
      field_simp
      linarith only [h₁]
    linarith only [h₂,g_upper ht,show Area.cap t ≤ 79/75*g t from min_le_right ..]

lemma rate_ok {k : ℕ} (hm : N ≤ m) (hk : rate k a b m w) :
    ValidRate (tval a) (tval b) ((weight m)⁻¹^2) (weight w) := by
  have hm' : (1000000:ℝ) ≤ m := by unfold N at hm; exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hl := low_pos a b
  have hh := hi_pos a b
  have hd := mid_pos a b
  have h₁ : (weight m)⁻¹^2 ≤ 1 := by
    unfold weight
    field_simp
    nlinarith
  unfold rate at hk
  split at hk
  · obtain ⟨hu,hw⟩ := hk
    have h₂ (t : ℝ) (ht : t ∈ Set.Icc (tval a) (tval b)) :
        (weight m)⁻¹^2 ≤ 79/75*g t := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (g_lower ht) (by norm_num : (0:ℝ) ≤ 79/75))
      have h : 75*(lowDen a b:ℝ)*1000000^2 ≤ 79*3*16384^2*(m:ℝ)^2 := by
        unfold N D at hu; exact_mod_cast hu
      unfold weight
      field_simp
      linarith only [h]
    split at hw
    · refine Or.inl ⟨?_,h₁,h₂⟩
      have h : 12*1000000*((m:ℝ)^2-1000000^2) ≤ (2*(w:ℝ)-1000000)*m^2 := by
        unfold N at hw; exact_mod_cast hw
      unfold weight
      field_simp
      linarith only [h]
    · refine Or.inr (Or.inl ⟨?_,h₁,h₂⟩)
      have h : 12*1000000*(79*12*16384^2*(m:ℝ)^2-75*(midDen a b:ℝ)*1000000^2) ≤
          75*(2*(w:ℝ)-1000000)*midDen a b*(m:ℝ)^2 := by
        unfold N D at hw; exact_mod_cast hw
      rw [g_mid]
      unfold weight
      field_simp
      linarith only [h]
  · right; right
    split at hk
    · obtain ⟨hu,hw⟩ := hk
      left
      constructor
      · have h : 1000000*(79*12*16384^2*(m:ℝ)^2-75*(midDen a b:ℝ)*1000000^2) ≤
            75*(2*(w:ℝ)-1000000)*midDen a b*(m:ℝ)^2 := by
          unfold N D at hw; exact_mod_cast hw
        rw [g_mid]
        unfold weight
        field_simp
        linarith only [h]
      · intro t ht
        apply le_trans (mul_le_mul_of_nonneg_left (g_upper ht) (by norm_num : (0:ℝ) ≤ 79/75))
        have h : 79*3*16384^2*(m:ℝ)^2 ≤ 75*(hiDen a b:ℝ)*1000000^2 := by
          unfold N D at hu; exact_mod_cast hu
        unfold weight
        field_simp
        linarith only [h]
    · obtain ⟨hu,hw⟩ := hk
      right
      intro t ht
      have h₂ : (weight m)⁻¹^2 ≤ 79/75*(3*16384^2/(hiDen a b:ℝ)) := by
        have h : 75*(hiDen a b:ℝ)*1000000^2 ≤ 79*3*16384^2*(m:ℝ)^2 := by
          unfold N D at hu; exact_mod_cast hu
        unfold weight
        field_simp
        linarith only [h]
      have h₃ : 1/2+6*(79/75*(3*16384^2/(hiDen a b:ℝ))-(weight m)⁻¹^2) ≤ weight w := by
        have h : 12*1000000*(79*3*16384^2*(m:ℝ)^2-75*(hiDen a b:ℝ)*1000000^2) ≤
            75*(2*(w:ℝ)-1000000)*hiDen a b*(m:ℝ)^2 := by
          unfold N D at hw; exact_mod_cast hw
        unfold weight
        field_simp
        linarith only [h]
      constructor <;> linarith only [h₂,h₃,g_upper ht,show Area.cap t ≤ 79/75*g t from min_le_right ..]

end Inaba13.Cone
