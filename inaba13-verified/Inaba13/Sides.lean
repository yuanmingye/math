import Inaba13.Diagonal

noncomputable section
namespace Inaba13.Short
open MeasureTheory Finset
open scoped Classical

def width (a b : ℝ) := (max a 0 + 0.25 * max (-b) 0 + 0.000013) * 100 / 199

def side (n c z : ℂ) :=
  box n (1-width (U n c) (V n c)) 1 0 0.25 z +
  box n (1-width (U n c) (-V n c)) 1 (-0.25) 0 z

def sides (c z : ℂ) :=
  (side A c z + side (-A) c z) + (side B c z + side (-B) c z) +
  (side C c z + side (-C) c z)

lemma side_nn (n c z) : 0 ≤ side n c z := add_nonneg (box_nn ..) (box_nn ..)

lemma sides_nn (c z) : 0 ≤ sides c z := by
  unfold sides
  repeat' first | exact side_nn .. | apply add_nonneg

lemma side_le {n : ℂ} (hn : Axis n) (c z) : side n c z ≤ sides c z := by
  unfold sides
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;>
    linarith [side_nn A c z,side_nn (-A) c z,side_nn B c z,
      side_nn (-B) c z,side_nn C c z,side_nn (-C) c z]

lemma side_mass {n : ℂ} (hn : ‖n‖ = 1) (c : ℂ) : Mass (side n c)
    (0.25 * (width (U n c) (V n c) + width (U n c) (-V n c))) := by
  have hw (a b : ℝ) : 1-width a b ≤ 1 := by
    unfold width
    linarith [le_max_right a 0,le_max_right (-b) 0]
  have h := (box_mass hn (hw (U n c) (V n c)) (by norm_num : (0:ℝ) ≤ 0.25)).add
    (box_mass hn (hw (U n c) (-V n c)) (by norm_num : (-0.25:ℝ) ≤ 0))
  convert h using 1
  ring

def cost (n c : ℂ) :=
  (2*|U n c| + 0.5*|V n c| + 0.000052) * 0.25 * 100 / 199

lemma pair_mass {n : ℂ} (hn : ‖n‖ = 1) (c : ℂ) :
    Mass (fun z => side n c z + side (-n) c z) (cost n c) := by
  have he (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (by linarith),zero_add]
    · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (by linarith),add_zero]
  convert (side_mass hn c).add (side_mass (n := -n) (by simp [hn]) c) using 1
  rw [show U (-n) c = -U n c by simp [U]; ring,show V (-n) c = -V n c by simp [V]; ring]
  unfold cost width
  simp only [neg_neg,← he]
  ring

lemma triple {x y z r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r) (he : y = x+z) :
    |x| + |y| + |z| ≤ 2*r := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  obtain ⟨h₅,h₆⟩ := abs_le.mp hz
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

lemma sides_mass (c : ℂ) : Mass (sides c) (cost A c + cost B c + cost C c) :=
  ((pair_mass a_unit c).add (pair_mass b_unit c)).add (pair_mass c_unit c)

lemma sides_cost {c : ℂ} (hc : ‖c‖ ≤ 1/128) :
    cost A c + cost B c + cost C c ≤ 0.00493 := by
  have hu := triple (uv_le a_unit c).1 (uv_le b_unit c).1 (uv_le c_unit c).1
    (by simp [U,A,B,C]; ring)
  have hv := triple (uv_le a_unit c).2 (uv_le b_unit c).2 (uv_le c_unit c).2
    (by simp [V,A,B,C]; ring)
  unfold cost
  linarith

lemma cross_bound {u t a b : ℝ} (hu : u ≤ 1) (ht : t ∈ Set.Icc 0 0.25)
    (ha : a ≤ 0.01) (he : (2-a)*(1-u) ≤ a-t*b+0.000013) : 1-width a b ≤ u := by
  have hb : t*(-b) ≤ 0.25 * max (-b) 0 := by
    calc
      _ ≤ t*max (-b) 0 := mul_le_mul_of_nonneg_left (le_max_left ..) ht.1
      _ ≤ _ := mul_le_mul_of_nonneg_right ht.2 (le_max_right ..)
  unfold width
  nlinarith [le_max_left a 0,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]

lemma side_ge {n c z : ℂ} {δ : ℝ} (hn : ‖n‖ = 1) (h : Small c δ)
    (hz : ‖z‖^2 ≤ 79/75) (hu : ‖z‖ ≤ ‖z-2*n‖) (hh : ‖z+c-2*n‖ ≤ ‖z‖ + δ) :
    1 ≤ side n c z := by
  have hz' : ‖z‖ ≤ 1.027 := by nlinarith
  have h₁ : U n z ≤ 1 := by nlinarith [sub_unit hn z,norm_nonneg z]
  have h₂ : 0.9959 ≤ U n z := by
    have ht := norm_sub_le (z+c-2*n) c
    rw [show z+c-2*n-c = z-2*n by ring] at ht
    have hw : ‖z-2*n‖ ≤ ‖z‖ + 0.007825 := by linarith [h.size,h.tiny]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hw 2,sub_unit hn z,hz']
  have h₃ : |V n z| ≤ 0.25 := by nlinarith [uv hn z,sq_abs (V n z)]
  have ha : U n c ≤ 0.01 := by linarith [(abs_le.mp (uv_le hn c).1).2,h.size]
  have he : (2-U n c)*(1-U n z) ≤ U n c-V n z*V n c+0.000013 := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [sub_unit hn,← uv hn (z+c),show U n (z+c)=U n z+U n c by simp [U]; ring,
      show V n (z+c)=V n z+V n c by simp [V]; ring] at ht
    nlinarith only [ht,uv hn z,uv hn c,sq_nonneg ‖c‖,
      mul_le_mul hz' h.tiny h.nn (by norm_num),pow_le_pow_left₀ h.nn h.tiny 2]
  unfold side
  rcases le_total 0 (V n z) with ht|ht
  · have htv := And.intro ht (abs_le.mp h₃).2
    have hw := cross_bound h₁ htv ha he
    apply le_add_of_le_of_nonneg _ (box_nn ..)
    rw [box,if_pos ⟨⟨hw,h₁⟩,htv⟩]
  · have htv : -V n z ∈ Set.Icc 0 0.25 := by constructor <;> linarith [(abs_le.mp h₃).1]
    have hw := cross_bound (b := -V n c) h₁ htv ha (by linarith)
    apply le_add_of_nonneg_of_le (box_nn ..)
    rw [box,if_pos ⟨⟨hw,h₁⟩,⟨(abs_le.mp h₃).1,ht⟩⟩]

end Inaba13.Short
