import Inaba13.Six

noncomputable section
namespace Inaba13.Short
open MeasureTheory Finset
open scoped Classical

structure Small (c : ℂ) (δ : ℝ) : Prop where
  pos : 0 < ‖c‖
  size : ‖c‖ ≤ 1/128
  nn : 0 ≤ δ
  tiny : δ ≤ 0.000012
  rel : δ ≤ 0.006 * ‖c‖

variable {c z : ℂ} {δ : ℝ}

lemma Small.neg (h : Small c δ) : Small (-c) δ := by
  exact ⟨by rw [norm_neg]; exact h.pos, by rw [norm_neg]; exact h.size,
    h.nn, h.tiny, by rw [norm_neg]; exact h.rel⟩

lemma unit_radial (h : 0 < ‖c‖) : ‖radial c‖ = 1 := by
  rw [radial,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self h.ne']

lemma plus_sq (h : 0 < ‖c‖) (z : ℂ) :
    ‖z+c‖^2 = ‖z‖^2 + 2*‖c‖*U (radial c) z + ‖c‖^2 := by
  have hu : ‖c‖*U (radial c) z = U c z := by
    have he : (‖c‖:ℂ)*radial c = c :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')
    conv => rhs; rw [← he]
    simp [U]; ring
  rw [ns (z+c),ns z,mul_assoc 2,hu,ns c]
  simp [U]; ring

def stripe (n : ℂ) (a b r s : ℝ) (z : ℂ) : ℝ :=
  box n a b r s z + box n a b (-s) (-r) z

lemma stripe_nn (n : ℂ) (a b r s : ℝ) (z) : 0 ≤ stripe n a b r s z :=
  add_nonneg (box_nn ..) (box_nn ..)

lemma stripe_mass {n} (hn : ‖n‖ = 1) {a b r s : ℝ} (hab : a ≤ b) (hrs : r ≤ s) :
    Mass (stripe n a b r s) (2*(b-a)*(s-r)) := by
  rw [show 2*(b-a)*(s-r) = (b-a)*(s-r) + (b-a)*(-r - -s) by ring]
  exact (box_mass hn hab hrs).add (box_mass hn hab (neg_le_neg hrs))

lemma stripe_ge {n : ℂ} {a b r s : ℝ} (hu : U n z ∈ Set.Icc a b)
    (hv : |V n z| ∈ Set.Icc r s) : 1 ≤ stripe n a b r s z := by
  unfold stripe
  rcases le_total 0 (V n z) with h|h
  · rw [abs_of_nonneg h] at hv
    apply le_add_of_le_of_nonneg _ (box_nn ..)
    rw [box,if_pos ⟨hu,hv⟩]
  · rw [abs_of_nonpos h] at hv
    apply le_add_of_nonneg_of_le (box_nn ..)
    have hv' : V n z ∈ Set.Icc (-s) (-r) := by constructor <;> linarith [hv.1,hv.2]
    rw [box,if_pos ⟨hu,hv'⟩]

def diag (c : ℂ) := stripe (radial c) (-‖c‖/2-0.0064) (-‖c‖/2+0.0064) 0.999 1.027
def bad (c : ℂ) := stripe (radial c) (-0.008) 0.008 1.026 1.17

lemma diag_mass (hp : 0 < ‖c‖) : Mass (diag c) 0.0007168 := by
  unfold diag
  convert stripe_mass (unit_radial hp)
    (by linarith : -‖c‖/2-0.0064 ≤ -‖c‖/2+0.0064) (by norm_num : (0.999:ℝ) ≤ 1.027) using 1
  ring

lemma bad_mass (hp : 0 < ‖c‖) : Mass (bad c) 0.004608 := by
  unfold bad
  convert stripe_mass (unit_radial hp)
    (by norm_num : (-0.008:ℝ) ≤ 0.008) (by norm_num : (1.026:ℝ) ≤ 1.17) using 1
  norm_num

lemma diag_ge (h : Small c δ) (hl : 1 ≤ ‖z‖) (hu : ‖z‖ ≤ 1.027)
    (hr : 1 ≤ ‖radial z + c‖ + δ) (hh : ‖z+c‖ ≤ ‖z‖ + δ) : 1 ≤ diag c z := by
  have hf (e : ℂ) (s : ℝ) : ‖(s:ℂ)*e+c‖^2 =
      s * ‖e+c‖^2 + (s^2-s)*‖e‖^2 + (1-s)*‖c‖^2 := by
    simp only [ns,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have he := hf (radial z) ‖z‖
  rw [show (‖z‖:ℂ)*radial z = z from
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith)),
    unit_radial (by linarith : 0 < ‖z‖),plus_sq h.pos] at he
  have hs : 1 - 2*δ ≤ ‖radial z + c‖^2 := by nlinarith [sq_nonneg (‖radial z + c‖-1)]
  have hsd : ‖z‖ * δ ≤ 1.027 * (0.006 * ‖c‖) :=
    mul_le_mul hu h.rel h.nn (by norm_num)
  have hl' : -‖c‖/2-0.0064 ≤ U (radial c) z := by
    apply le_of_mul_le_mul_left _ h.pos
    have hm := mul_le_mul_of_nonneg_left hs (norm_nonneg z)
    have hn := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖c‖)
    nlinarith only [he,hm,hn,hsd,h.pos,mul_le_mul_of_nonneg_right h.size (norm_nonneg c)]
  have hu' : U (radial c) z ≤ -‖c‖/2+0.0064 := by
    apply le_of_mul_le_mul_left _ h.pos
    have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [plus_sq h.pos] at ht
    nlinarith only [ht,hsd,h.pos,mul_le_mul h.tiny h.rel h.nn (by norm_num)]
  apply stripe_ge ⟨hl',hu'⟩
  have hn := unit_radial h.pos
  refine ⟨?_,le_trans (uv_le hn z).2 hu⟩
  have hb : |U (radial c) z| ≤ 0.011 := by rw [abs_le]; constructor <;> linarith [h.size,h.pos]
  nlinarith [uv hn z,sq_abs (U (radial c) z),sq_abs (V (radial c) z),
    abs_nonneg (V (radial c) z),abs_nonneg (U (radial c) z)]

end Inaba13.Short
