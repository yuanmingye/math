import Inaba13.Align

/-! Four nested angular intervals. As the relative displacement gets
closer to a lattice vector, use a larger disk at each of the two holes. -/
noncomputable section
namespace Inaba13.Four
open MeasureTheory Finset Deep
open scoped Classical
set_option maxHeartbeats 1000000

lemma disk (c : ℂ) {R : ℝ} (hp : 0 < R) (hs : R ≤ 1) :
    0.905 * R^2 ≤ ∫ p : ℝ × ℝ, Disks.hit R (c+chart p.1 p.2) ∂square := by
  refine le_trans ?_ (Disks.hit_shift R hp hs c)
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt 3)).mpr
  have hu : Real.sqrt 3 ≤ 1.733 := Real.sqrt_le_iff.mpr (by norm_num)
  have h : 0.905 * (2*Real.sqrt 3) ≤ Real.pi := by linarith only [Real.pi_gt_d20,hu]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg R)]

lemma high {R : ℝ} (z : ℂ) (ha : R ≤ gap (z+hole) → R ≤ gap (z-hole) → False) :
    1.1547 - R ≤ gap z := by
  by_contra! h
  apply ha
  · have h₁ := gap_sub_le (z+hole) z
    rw [add_sub_cancel_left] at h₁
    linarith only [h,h₁,deep_hole]
  · have h₁ := gap_sub_le z (z-hole)
    rw [sub_sub_cancel] at h₁
    linarith only [h,h₁,deep_hole]

lemma endpoints {a b z : ℂ} {R d : ℝ} (hc : R+d ≤ 0.128) (hd : 0 ≤ d)
    (ha : gap z ≤ gap a+d) (hb : gap z ≤ gap b+d) :
    Disks.hit R (z+hole) + Disks.hit R (z-hole) ≤ dark a b := by
  have sep := gap_sub_le (z+hole) (z-hole)
  rw [show z+hole-(z-hole) = hole+hole by ring] at sep
  have nice (hs : 1.1547-R ≤ gap z) : 79/75 < gap a^2 ∧ 79/75 < gap b^2 := by
    have h₁ : 1.0267 ≤ gap a := by linarith
    have h₂ : 1.0267 ≤ gap b := by linarith
    constructor <;> nlinarith
  simp only [Disks.hit,Set.indicator_apply,Pi.one_apply,Set.mem_setOf_eq,dark]
  by_cases h : 1.1547-R ≤ gap z
  · rw [if_pos (nice h)]
    split_ifs <;> linarith [two_holes]
  · have ha' : ¬gap (z+hole) < R := fun he => h (high z (by intros; linarith))
    have hb' : ¬gap (z-hole) < R := fun he => h (high z (by intros; linarith))
    rw [if_neg ha', if_neg hb']
    split <;> norm_num

theorem at_angle (x y : ℂ) {R d : ℝ} (hp : 0 < R) (hd : 0 ≤ d)
    (hc : R+d ≤ 0.128) (h : gap (y-x) ≤ 2*d) :
    1.81 * R^2 ≤ ∫ p : ℝ × ℝ, dark (x+chart p.1 p.2) (y+chart p.1 p.2) ∂square := by
  have hs : R ≤ 1 := by linarith
  obtain ⟨k,hk⟩ := nearest (y-x)
  let t := (y-x-lat k)/2
  have ht : ‖t‖ ≤ d := by
    unfold t
    rw [norm_div,← hk,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith
  let z := x+t
  have hu (c : ℂ) : gap (z+c) ≤ gap (x+c)+d := by
    have hh : gap (z+c) ≤ gap (x+c) + dist (z+c) (x+c) := Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm,show z+c-(x+c) = t by unfold z; ring] at hh
    linarith
  have hv (c : ℂ) : gap (z+c) ≤ gap (y+c)+d := by
    have hh : gap (z+c+lat k) ≤ gap (y+c) + dist (z+c+lat k) (y+c) :=
      Metric.infDist_le_infDist_add_dist
    rw [gap_add,dist_eq_norm,show z+c+lat k-(y+c) = -t by unfold z t; ring,norm_neg] at hh
    linarith
  have hi (a : ℂ) := Disks.hit_int R (μ := square) ((measurable_const (a := a)).add chart_cont.measurable)
  have hdark := dark_int (μ := square) ((measurable_const (a := x)).add chart_cont.measurable)
    ((measurable_const (a := y)).add chart_cont.measurable)
  have hg := integral_mono ((hi (z+hole)).add (hi (z-hole))) hdark (fun p => by
    simp only [Pi.add_apply,add_right_comm z hole,show ∀ c : ℂ, z-hole+c = z+c-hole by intro; ring]
    exact endpoints hc hd (hu _) (hv _))
  rw [integral_add' (hi _) (hi _)] at hg
  exact le_trans (by linarith only [disk (z+hole) hp hs,disk (z-hole) hp hs]) hg

def band (D : ℝ) (v : ℂ) (t : ℝ) : ℝ :=
  if gap (rot t*v) ≤ D then 1 else 0

lemma band_int (D : ℝ) (v : ℂ) {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (band D v) μ := by
  have h : MeasurableSet {t | gap (rot t*v) ≤ D} :=
    measurableSet_le (gap_cont.comp (rot_cont.mul continuous_const)).measurable measurable_const
  exact (integrable_const (μ := μ) (1:ℝ)).indicator h

lemma band_period (D : ℝ) (v : ℂ) : Function.Periodic (band D v) (1/6) := by
  intro t
  have eq : gap (rot (t+1/6)*v) = gap (rot t*v) := by
    rw [add_comm t,rot_add,mul_assoc]
    exact sixth.gap_eq _
  simp only [band,eq]

structure Window (w D : ℝ) : Prop where
  pos : 0 ≤ w
  small : 2*w ≤ 1/6
  dist : (1/32)^2 + (65/16)*(6.284*w)^2 ≤ D^2
  rad : 0 ≤ D

lemma near {r w D : ℝ} (hw : Window w D) (hr : critical r) {t : ℝ}
    (ht : t ∈ Set.Icc (-w) w) : band D (r:ℂ) t = 1 := by
  rcases hr with ⟨hl,hu⟩
  have hp : 0 ≤ r := by linarith
  have ha : |2*Real.pi*(t-0)| ≤ 6.284*w := by
    rw [sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact mul_le_mul (by linarith only [Real.pi_lt_d20]) (abs_le.mpr ht) (abs_nonneg _) (by norm_num)
  have hb : (r-2)^2 ≤ (1/32:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hd := Stride.Block.chord r 2 t 0 hp (by norm_num)
  have hg : rot 0*((2:ℝ):ℂ) = lat (1,0) := by
    apply Complex.ext <;> norm_num [rot,lat,chart]
  rw [hg] at hd
  have he : (2*Real.pi*(t-0))^2 ≤ (6.284*w)^2 := by
    rw [← sq_abs]
    gcongr
  have hb' := mul_le_mul (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2)) he
    (sq_nonneg _) (by norm_num)
  unfold band
  refine if_pos ((gap_le _ (1,0)).trans ?_)
  nlinarith only [hd,hb,hb',hw.rad,hw.dist]

lemma sector {r w D : ℝ} (hw : Window w D) (hr : critical r) (a : ℝ) :
    2*w ≤ ∫ t in a..a+1/6, band D (r:ℂ) t := by
  let f := band D (r:ℂ)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff,Set.uIoc]
    exact band_int _ _
  have hk : ∀ t, 0 ≤ f t := fun t => by unfold f band; split <;> norm_num
  rw [(band_period _ _).intervalIntegral_add_eq a (-w)]
  have hf : -w ≤ w := by linarith only [hw.pos]
  have hm := intervalIntegral.integral_mono_interval (f := f)
    (le_refl (-w)) hf (by linarith only [hw.small] : w ≤ -w+1/6)
    (Filter.Eventually.of_forall hk) (hi _ _)
  refine le_trans ?_ hm
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
    intro t ht
    rw [Set.uIcc_of_le hf] at ht
    exact near hw hr ht),intervalIntegral.integral_const]
  simp
  linarith

lemma real_band {r w D : ℝ} (hw : Window w D) (hr : critical r) :
    12*w ≤ ∫ t, band D (r:ℂ) t ∂uniform := by
  let a : ℕ → ℝ := fun j => j/6
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := band D (r:ℂ)) (n := 6) (a := a) (fun _ _ => by
      rw [intervalIntegrable_iff,Set.uIoc]
      exact band_int _ _)
  rw [show a 0 = 0 by simp [a], show a 6 = 1 by norm_num [a]] at hs
  unfold uniform
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← hs]
  have bound (k : ℕ) (_ : k ∈ range 6) :
      2*w ≤ ∫ t in a k..a (k+1), band D (r:ℂ) t := by
    rw [show a (k+1) = a k+1/6 by unfold a; push_cast; ring]
    exact sector hw hr _
  refine le_trans ?_ (sum_le_sum bound)
  norm_num
  linarith

lemma spread {w D : ℝ} (hw : Window w D) {v : ℂ} (h : critical ‖v‖) :
    12*w ≤ ∫ t, band D v t ∂uniform := by
  have hp : Function.Periodic (band D (‖v‖:ℂ)) 1 := fun t => by simp only [band,rot_period]
  have ha := real_band hw h
  rw [← unit_shift hp (v.arg / (2*Real.pi))] at ha
  simpa only [band,rot_phase] using ha

/-- Increments of the four nested lower estimates. At the smallest
distance the sum is 0.0192, the other levels give 0.0133, 0.0083, 0.0045. -/
def lower (v : ℂ) (t : ℝ) :=
  0.0059 * band 0.05 v t + 0.005 * band 0.084 v t +
  0.0038 * band 0.12 v t + 0.0045 * band 0.156 v t

lemma lower_int (v : ℂ) : Integrable (lower v) uniform :=
  ((((band_int _ _).const_mul _).add ((band_int _ _).const_mul _)).add
     ((band_int _ _).const_mul _)).add ((band_int _ _).const_mul _)

lemma lower_mean {v : ℂ} (h : critical ‖v‖) :
    0.0016308 ≤ ∫ t, lower v t ∂uniform := by
  have h₁ := spread (show Window 0.003 0.05 by constructor <;> norm_num) h
  have h₂ := spread (show Window 0.006 0.084 by constructor <;> norm_num) h
  have h₃ := spread (show Window 0.009 0.12 by constructor <;> norm_num) h
  have h₄ := spread (show Window 0.012 0.156 by constructor <;> norm_num) h
  have hi (c D : ℝ) : Integrable (fun t => c*band D v t) uniform := (band_int _ _).const_mul _
  have i₁ := hi 0.0059 0.05
  have i₂ := hi 0.005 0.084
  have i₃ := hi 0.0038 0.12
  have i₄ := hi 0.0045 0.156
  unfold lower
  have h₅ := integral_add ((i₁.add i₂).add i₃) i₄
  have h₆ := integral_add (i₁.add i₂) i₃
  simp only [Pi.add_apply] at h₅ h₆
  rw [h₅,h₆,integral_add i₁ i₂]
  simp only [integral_const_mul]
  linarith only [h₁,h₂,h₃,h₄]

lemma lower_le (x y : ℂ) (t : ℝ) :
    lower (y-x) t ≤ ∫ p : ℝ × ℝ,
      dark (rot t*x+chart p.1 p.2) (rot t*y+chart p.1 p.2) ∂square := by
  let v := rot t*y - rot t*x
  have hv : rot t*(y-x) = v := mul_sub _ _ _
  have hw (D) : band D (y-x) t ≤ 1 := by
    unfold band
    split <;> norm_num
  have ez (D : ℝ) (hd : ¬gap v ≤ D) : band D (y-x) t = 0 := by
    simp only [band,hv,if_neg hd]
  unfold lower
  by_cases h₁ : gap v ≤ 0.05
  · have h := at_angle (rot t*x) (rot t*y) (R := 0.103) (d := 0.025)
      (by norm_num) (by norm_num) (by norm_num) (by change gap v ≤ _; linarith)
    linarith only [h,hw 0.05,hw 0.084,hw 0.12,hw 0.156]
  rw [ez _ h₁]
  by_cases h₂ : gap v ≤ 0.084
  · have h := at_angle (rot t*x) (rot t*y) (R := 0.086) (d := 0.042)
      (by norm_num) (by norm_num) (by norm_num) (by change gap v ≤ _; linarith)
    linarith only [h,hw 0.084,hw 0.12,hw 0.156]
  rw [ez _ h₂]
  by_cases h₃ : gap v ≤ 0.12
  · have h := at_angle (rot t*x) (rot t*y) (R := 0.068) (d := 0.060)
      (by norm_num) (by norm_num) (by norm_num) (by change gap v ≤ _; linarith)
    linarith only [h,hw 0.12,hw 0.156]
  rw [ez _ h₃]
  by_cases h₄ : gap v ≤ 0.156
  · have h := at_angle (rot t*x) (rot t*y) (R := 0.05) (d := 0.078)
      (by norm_num) (by norm_num) (by norm_num) (by change gap v ≤ _; linarith)
    linarith only [h,hw 0.156]
  simp only [ez _ h₄,mul_zero,add_zero]
  apply integral_nonneg
  intro
  simp only [dark,Pi.zero_apply]
  split <;> norm_num

theorem both (x y : ℂ) (h : critical (dist x y)) :
    0.0016308 ≤ ∫ u, dark (place u x) (place u y) ∂sample := by
  have hv : critical ‖y-x‖ := by rwa [dist_comm,dist_eq_norm] at h
  have hj := dark_int (μ := sample) (place_cont x).measurable (place_cont y).measurable
  unfold sample at hj ⊢
  rw [integral_prod _ hj]
  exact (lower_mean hv).trans
    (integral_mono (lower_int _) hj.integral_prod_left (lower_le x y))

end Inaba13.Four
