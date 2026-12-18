import Inaba13.Disks

/-! A second-order correction. A pair nearly a lattice vector apart has a
positive probability of falling simultaneously in the two deep-gap events. -/
noncomputable section
namespace Inaba13.Deep
open MeasureTheory Short Joint Finset
open scoped Classical
set_option maxHeartbeats 1000000

def hole := chart (1/3) (1/3)

lemma gap_sub_le (a b : ℂ) : gap (a-b) ≤ gap a + gap b := by
  obtain ⟨k,hk⟩ := nearest a
  obtain ⟨l,hl⟩ := nearest b
  rw [hk,hl]
  apply (gap_le _ (k-l)).trans
  rw [lat_sub,show a-b-(lat k-lat l) = (a-lat k)-(b-lat l) by ring]
  exact norm_sub_le _ _

lemma deep_hole : 1.1547 ≤ gap hole := by
  obtain ⟨⟨a,b⟩,h⟩ := nearest hole
  rw [h]
  let z := a*a+a*b+b*b-a-b
  have eq : ‖hole-lat (a,b)‖^2 = 4/3 + 4*(z:ℝ) := by
    rw [ns]
    simp only [hole,lat,chart,Complex.sub_re,Complex.sub_im,z]
    push_cast
    linear_combination ((1/3-(b:ℝ))^2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  have hz : 0 ≤ z := by
    by_contra! hneg
    have hz' : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith [sq_nonneg ‖hole-lat (a,b)‖]
  have hz' : (0:ℝ) ≤ z := by exact_mod_cast hz
  nlinarith only [eq,hz',norm_nonneg (hole-lat (a,b))]

lemma two_holes : 1.1547 ≤ gap (hole+hole) := by
  have eq : hole = -(hole+hole)+lat (1,1) := by
    apply Complex.ext <;> norm_num [hole,lat,chart]
    ring
  have g : gap (0:ℂ) ≤ 0 := by
    have hz : lat (0,0) = 0 := by apply Complex.ext <;> simp [lat,chart]
    simpa [hz] using gap_le 0 (0,0)
  have h := gap_sub_le 0 (hole+hole)
  rw [zero_sub] at h
  have d := deep_hole
  rw [eq,gap_add] at d
  linarith

def margin : ℝ := 0.08
lemma positive : 0 < margin := by norm_num [margin]
lemma small_le : margin ≤ 1 := by norm_num [margin]

theorem hit_shift (c : ℂ) :
    0.0058 ≤ ∫ p : ℝ × ℝ, Disks.hit margin (c+chart p.1 p.2) ∂square := by
  refine le_trans ?_ (Disks.hit_shift margin positive small_le c)
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt 3)).mpr
  have hu : Real.sqrt 3 ≤ 1.733 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  unfold margin
  linarith only [Real.pi_gt_d20,hu]


def dark (x y : ℂ) : ℝ :=
  if 79/75 < gap x ^ 2 ∧ 79/75 < gap y ^ 2 then 1 else 0

lemma dark_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {x y : X → ℂ} (hx : Measurable x) (hy : Measurable y) :
    Integrable (fun u => dark (x u) (y u)) μ := by
  have hm (f : X → ℂ) (hf : Measurable f) : MeasurableSet {u | 79/75 < gap (f u) ^ 2} :=
    measurableSet_lt measurable_const ((gap_cont.measurable.comp hf).pow_const 2)
  convert (integrable_const (μ := μ) (1:ℝ)).indicator ((hm x hx).inter (hm y hy)) using 1
  funext u
  simp [Set.indicator,dark]

lemma hit_deep (z : ℂ) (ha : 0.08 ≤ gap (z+hole) → 0.08 ≤ gap (z-hole) → False) :
    1.0747 ≤ gap z := by
  by_contra! h
  apply ha
  · have h₁ := gap_sub_le (z+hole) z
    rw [add_sub_cancel_left] at h₁
    linarith only [h,h₁,deep_hole]
  · have h₁ := gap_sub_le z (z-hole)
    rw [sub_sub_cancel] at h₁
    linarith only [h,h₁,deep_hole]

lemma pointwise {a b z : ℂ} (ha : gap z ≤ gap a+0.0475) (hb : gap z ≤ gap b+0.0475) :
    Disks.hit margin (z+hole) + Disks.hit margin (z-hole) ≤ dark a b := by
  have sep := gap_sub_le (z+hole) (z-hole)
  rw [show z+hole-(z-hole) = hole+hole by ring] at sep
  have nice (hs : 1.0747 ≤ gap z) : 79/75 < gap a^2 ∧ 79/75 < gap b^2 := by
    constructor <;> nlinarith
  simp only [Disks.hit,margin,Set.indicator_apply,Pi.one_apply,Set.mem_setOf_eq,dark]
  by_cases h : 1.0747 ≤ gap z
  · rw [if_pos (nice h)]
    split_ifs <;> linarith [two_holes]
  · have ha' : ¬gap (z+hole) < 0.08 := fun he => h (hit_deep z (by intros; linarith))
    have hb' : ¬gap (z-hole) < 0.08 := fun he => h (hit_deep z (by intros; linarith))
    rw [if_neg ha', if_neg hb']
    split <;> norm_num

theorem at_angle (x y : ℂ) (h : gap (y-x) ≤ 0.095) :
    0.0116 ≤ ∫ p : ℝ × ℝ, dark (x+chart p.1 p.2) (y+chart p.1 p.2) ∂square := by
  obtain ⟨k,hk⟩ := nearest (y-x)
  let t := (y-x-lat k)/2
  have ht : ‖t‖ ≤ 0.0475 := by
    unfold t
    rw [norm_div,← hk,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith
  let z := x+t
  have hu (c : ℂ) : gap (z+c) ≤ gap (x+c)+0.0475 := by
    have hh : gap (z+c) ≤ gap (x+c) + dist (z+c) (x+c) := Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm,show z+c-(x+c) = t by unfold z; ring] at hh
    linarith
  have hv (c : ℂ) : gap (z+c) ≤ gap (y+c)+0.0475 := by
    have hh : gap (z+c+lat k) ≤ gap (y+c) + dist (z+c+lat k) (y+c) :=
      Metric.infDist_le_infDist_add_dist
    rw [gap_add,dist_eq_norm,show z+c+lat k-(y+c) = -t by unfold z t; ring,norm_neg] at hh
    linarith
  have hi (a : ℂ) := Disks.hit_int margin (μ := square) ((measurable_const (a := a)).add chart_cont.measurable)
  have hd := dark_int (μ := square) ((measurable_const (a := x)).add chart_cont.measurable)
    ((measurable_const (a := y)).add chart_cont.measurable)
  have hg := integral_mono ((hi (z+hole)).add (hi (z-hole))) hd (fun p => by
    simp only [Pi.add_apply,add_right_comm z hole,show ∀ c : ℂ, z-hole+c = z+c-hole by intro; ring]
    exact pointwise (hu _) (hv _))
  rw [integral_add' (hi _) (hi _)] at hg
  exact le_trans (by linarith only [hit_shift (z+hole),hit_shift (z-hole)]) hg

end Inaba13.Deep
