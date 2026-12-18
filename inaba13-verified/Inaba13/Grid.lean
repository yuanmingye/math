import Inaba13.Taylor

noncomputable section
namespace Inaba13.Fixed
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/-- First change to lattice coordinates, then use 32 fractional bits. -/
def scaledY (x : ℤ) := si x * invRoot / scale
def scaledX (x : ℤ) := (co x - scaledY x) / 2
def bits (v : ℤ) := v * turnScale / scale
def coord (v : ℤ) (q : ℕ) := ((2*(q:ℤ)+1)*bits v + turnScale) / (2*turnScale)
def location (Q q i : ℕ) :=
  (coord (scaledX (theta Q i)) q,coord (scaledY (theta Q i)) q)

def uy (z : ℂ) := z.im/Real.sqrt 3
def ux (z : ℂ) := (z.re-uy z)/2

lemma root_err : |(invRoot:ℝ) - 1000000000000000 / Real.sqrt 3| ≤ 1 := by
  have hp : 0 < Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  norm_num [invRoot,abs_le]
  constructor <;> field_simp <;> nlinarith

lemma y_error {x : ℤ} {z : ℂ} (hz : ‖z‖ = 1)
    (he : ‖(scale:ℂ)*z - poly x‖ ≤ 176) :
    |1000000000000000 * uy z - (scaledY x:ℝ)| ≤ 180 := by
  have hh := (Complex.abs_im_le_norm _).trans he
  simp [scale,poly] at hh
  have hv : |(invRoot:ℝ)/1000000000000000| ≤ 1 := by norm_num [invRoot]
  have h₁ := mul_le_mul hh hv (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁
  have h₂ := mul_le_mul ((Complex.abs_im_le_norm z).trans hz.le) root_err
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₂
  have h₃ := int_err (si x * invRoot) (show (0:ℤ) < scale by decide)
  change |1000000000000000 * (z.im/Real.sqrt 3) - ((si x * invRoot / scale : ℤ):ℝ)| ≤ 180
  unfold scale at h₃ ⊢
  push_cast at h₃
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨c,d⟩ := abs_le.mp h₂
  obtain ⟨e,f⟩ := abs_le.mp h₃
  rw [abs_le]
  rw [div_eq_mul_inv] at c d ⊢
  constructor <;> linarith

lemma xy_error {Q i : ℕ} (hi : i < 2*Q) :
    |1000000000000000*ux (rot (mid Q i)) - (scaledX (theta Q i):ℝ)| ≤ 180 ∧
    |1000000000000000*uy (rot (mid Q i)) - (scaledY (theta Q i):ℝ)| ≤ 180 := by
  have he := ray_bound hi
  have hy := y_error (rot_norm _) he
  have h := (Complex.abs_re_le_norm _).trans he
  simp [scale,poly] at h
  have h₁ := int_err (co (theta Q i)-scaledY (theta Q i)) (by decide : (0:ℤ) < 2)
  push_cast at h₁
  refine ⟨?_,hy⟩
  unfold ux scaledX
  rw [abs_le] at h hy h₁ ⊢
  constructor <;> linarith

lemma coord_error {v : ℤ} {a : ℝ} (hv : |1000000000000000*a - v| ≤ 180)
    {q : ℕ} (hq : q < 100000) :
    |((q:ℝ)+1/2)*a - (coord v q:ℝ)| ≤ 0.501 := by
  have he : |a - (bits v:ℝ)/4294967296| ≤ 1/1000000000 := by
    have hb := int_err (v*turnScale) (show (0:ℤ) < scale by decide)
    unfold bits turnScale scale at *
    push_cast at hb
    rw [abs_le] at hv hb ⊢
    constructor <;> linarith
  have hd : (q:ℝ)+1/2 ≤ 100000 := by
    have : (q:ℝ)+1 ≤ 100000 := by exact_mod_cast hq
    linarith
  have hq' : (0:ℝ) ≤ q+1/2 := by positivity
  have hm := mul_le_mul hd he (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg hq',← abs_mul,abs_le] at hm
  have hh := int_div ((2*(q:ℤ)+1)*bits v + turnScale)
    (show (0:ℤ) < 2*turnScale by decide)
  unfold coord
  unfold turnScale at hh ⊢
  push_cast at hh
  rw [abs_le]
  constructor <;> linarith

/-- No sampled trigonometric value needs to be taken on trust. -/
theorem sample_snaps {L Q q i : ℕ} (hL : 0 < L) (hq : q < 100000) (hi : i < 2*Q) :
    Snaps L (polarMid L Q q i) (location Q q i) := by
  let z := rot (mid Q i)
  let r := ((q:ℝ)+1/2)/(L:ℝ)
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨hx,hy⟩ := xy_error hi
  refine ⟨r*ux z,r*uy z,?_,?_,?_⟩
  · change z*(r:ℂ) = _
    apply Complex.ext <;> simp [chart,ux,uy] <;> field_simp; ring
  · rw [mul_right_comm,show r * L = (q:ℝ)+1/2 from div_mul_cancel₀ _ hl.ne']
    exact coord_error hx hq
  · rw [mul_right_comm,show r * L = (q:ℝ)+1/2 from div_mul_cancel₀ _ hl.ne']
    exact coord_error hy hq

end Inaba13.Fixed
