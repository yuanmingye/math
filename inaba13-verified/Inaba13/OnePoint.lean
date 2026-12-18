import Inaba13.MarginProbability
import Inaba13.Disks

/-! The fixed-angle probability used for the small auxiliary groups. -/
noncomputable section
namespace Inaba13.Groups
open MeasureTheory Margin

def hit := Disks.hit radius

theorem hit_shift (c : ℂ) :
    0.906 ≤ ∫ p : ℝ × ℝ, hit (c+chart p.1 p.2) ∂square := by
  refine le_trans ?_ (Disks.hit_shift radius positive smaller.le c)
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt 3)).mpr
  have hu : Real.sqrt 3 ≤ 1.733 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  unfold radius
  linarith only [Real.pi_gt_d20,hu]

theorem hit_mean (x : ℂ) : 0.906 ≤ ∫ u, hit (place u x) ∂sample := by
  have hi := Disks.hit_int radius (μ := sample) (place_cont x).measurable
  unfold hit
  unfold sample at hi ⊢
  rw [integral_prod _ hi]
  refine le_trans ?_ (integral_mono (integrable_const _) hi.integral_prod_left
    (fun t => hit_shift (rot t*x)))
  simp [integral_const,Measure.real]

end Inaba13.Groups
