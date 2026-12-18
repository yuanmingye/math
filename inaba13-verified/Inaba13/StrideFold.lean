import Inaba13.StrideGeometry

noncomputable section
namespace Inaba13.Stride
open Inaba13.Fixed
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000

/- The periodicity argument used for the old lookup table works with an
arbitrary enlargement. This lets several radial steps use a common table. -/

def value (δ : ℝ) (L : ℕ) (i j : ℤ) := envelopeMean (snap L (i,j)) δ

variable (δ : ℝ)

lemma lattice_period {L : ℕ} (hL : 0 < L) (i j a b : ℤ) :
    value δ L (i+L*a) (j+L*b) = value δ L i j := by
  have hl : (L:ℝ) ≠ 0 := by positivity
  have he : snap L (i+L*a,j+L*b) = snap L (i,j) + lat (a,b) := by
    simp only [snap,lat,← chart_add,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    congr 1 <;> field_simp
  unfold value
  rw [he,periodic]

lemma wrap {L : ℕ} (hL : 0 < L) (i j : ℤ) :
    value δ L i j = value δ L (i%L) (j%L) := by
  simpa only [Int.emod_add_mul_ediv] using
    lattice_period δ hL (i%L) (j%L) (i/L) (j/L)

lemma spin60 (L : ℕ) (i j : ℤ) : value δ L (-j) (i+j) = value δ L i j := by
  have he : snap L (-j,i+j) = rot (1/6) * snap L (i,j) := by
    have hr : 2*Real.pi*(1/6) = Real.pi/3 := by ring
    apply Complex.ext <;> simp only [rot,hr,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_three,
      Real.cos_pi_div_three,snap,chart,Int.cast_neg,Int.cast_add]
    · linear_combination ((j:ℝ)/L)/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    · ring
  unfold value
  rw [he]
  exact sixth.mean _ _

lemma reflect (L : ℕ) (i j : ℤ) : value δ L (i+j) (-j) = value δ L i j := by
  have he : snap L (i+j,-j) = conj (snap L (i,j)) := by
    apply Complex.ext <;> simp [snap,chart] <;> ring
  unfold value
  rw [he]
  exact mirror.mean _ _

lemma swap (L : ℕ) (i j : ℤ) : value δ L j i = value δ L i j := by
  simpa using (spin60 δ L (i+j) (-j)).trans (reflect δ L i j)

lemma both_neg (L : ℕ) (i j : ℤ) : value δ L (-i) (-j) = value δ L i j := by
  have h := spin60 δ L i j
  have g := spin60 δ L (-j) (i+j)
  rw [show -j+(i+j)=i by ring] at g
  have e := spin60 δ L (-(i+j)) i
  rw [show -(i+j)+i = -j by ring] at e
  exact e.trans (g.trans h)

lemma order_eq (L : ℕ) (i j : ℤ) : value δ L (max i j) (min i j) = value δ L i j := by
  rcases le_total i j with h|h
  · rw [max_eq_right h,min_eq_left h,swap]
  · rw [max_eq_left h,min_eq_right h]

lemma fold_ok {L : ℕ} (hL : 0 < L) {i j : ℤ} (hj : 0 ≤ j) (hji : j ≤ i) (hi : i < L) :
    Wedge L (foldCell L i j) ∧
      value δ L (foldCell L i j).1 (foldCell L i j).2 = value δ L i j := by
  constructor
  · unfold foldCell ordered Wedge
    split_ifs <;> dsimp <;> omega
  · unfold foldCell
    split_ifs with h₁ h₂ h₃
    · rfl
    · simp only
      have he := lattice_period δ hL (-j) (-i) 1 1
      rw [show -j+(L:ℤ)*1 = L-j by ring,show -i+(L:ℤ)*1 = L-i by ring] at he
      rw [he,both_neg δ,swap δ]
    · simp only [ordered,order_eq δ]
      have he := lattice_period δ hL i j (-1) 0
      rw [mul_zero,add_zero,mul_neg_one,← sub_eq_add_neg] at he
      rw [← he,← reflect δ L (i-L) j,← both_neg δ L (i-L+j) (-j),neg_neg]
      congr 1; ring
    · simp only [ordered,order_eq δ]
      have he := lattice_period δ hL i j (-1) 0
      rw [mul_zero,add_zero,mul_neg_one,← sub_eq_add_neg] at he
      rw [← he,← swap δ L (i-L) j,← spin60 δ L j (i-L)]
      congr 1 <;> ring

/-- The reflected, rotated and translated representatives are in the
small triangular table, and give exactly the same mean. -/
theorem rep_ok {L : ℕ} (hL : 0 < L) (k : ℤ × ℤ) :
    Wedge L (rep L k) ∧ value δ L (rep L k).1 (rep L k).2 = value δ L k.1 k.2 := by
  have hl : (0:ℤ) < L := by omega
  have h := fold_ok δ hL (i := max (k.1%L) (k.2%L)) (j := min (k.1%L) (k.2%L))
    (le_min (Int.emod_nonneg _ hl.ne') (Int.emod_nonneg _ hl.ne'))
    (min_le_max ..) (max_lt (Int.emod_lt_of_pos _ hl) (Int.emod_lt_of_pos _ hl))
  exact ⟨h.1,h.2.trans ((order_eq δ ..).trans (wrap δ hL _ _).symm)⟩

end Inaba13.Stride
