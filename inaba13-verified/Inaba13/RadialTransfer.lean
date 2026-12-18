import Inaba13.Dangers

/-!
Compare the area of a shell of exposed positions with a thinner shell
of successful positions in the same directions. Only the scaling of
Lebesgue measure in the plane is used.
-/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory
open scoped Classical
set_option maxHeartbeats 1000000

def factor : ℝ := 274000
lemma factor_pos : 0 < factor := by norm_num [factor]

lemma radial_meas : Measurable radial :=
  measurable_id.div (Complex.continuous_ofReal.measurable.comp measurable_id.norm)

def light (R : Set ℂ) (r : ℝ) :=
  ({z : ℂ | ‖z‖ < r ∧ radial z ∈ R} : Set ℂ).indicator (1 : ℂ → ℝ)

lemma light_int {R : Set ℂ} (hm : MeasurableSet R) (r : ℝ) : Integrable (light R r) := by
  have hh : MeasurableSet {z : ℂ | ‖z‖ < r ∧ radial z ∈ R} :=
    (measurableSet_lt measurable_id.norm measurable_const).inter (radial_meas hm)
  refine (integrable_indicator_iff hh).mpr (integrableOn_const ?_)
  refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (show volume (Metric.ball (0:ℂ) r) < ⊤ from measure_ball_lt_top))
  intro z hz
  rw [Metric.mem_ball,dist_zero_right]
  exact hz.1

lemma radial_positive (z : ℂ) {r : ℝ} (hr : 0 < r) : radial (r • z) = radial z := by
  rw [radial,norm_smul,Real.norm_of_nonneg hr.le,Complex.real_smul,Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  rfl

lemma light_area (R : Set ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ z, light R r z) = r^2*(∫ z, light R 1 z) := by
  have hu (z : ℂ) : ‖r⁻¹ • z‖ < 1 ↔ ‖z‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_lt_iff₀ hr, mul_one]
  have he (z : ℂ) : light R 1 (r⁻¹ • z) = light R r z := by
    simp only [light,Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply,hu,radial_positive z (inv_pos.mpr hr)]
  have ht := Measure.integral_comp_inv_smul_of_nonneg volume (light R 1) hr.le
  have hf : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  simp only [he,hf,smul_eq_mul] at ht
  exact ht

def transfer (R : Set ℂ) (z : ℂ) :=
  (light R 1.027 z - light R 1 z) - factor * (light R 1 z - light R rho z)

theorem transfer_mass {R : Set ℂ} (hm : MeasurableSet R) :
    Integrable (transfer R) ∧ (∫ z, transfer R z) ≤ 0 := by
  have a := light_int hm 1.027
  have b := light_int hm 1
  have c := light_int hm rho
  refine ⟨(a.sub b).sub ((b.sub c).const_mul factor),?_⟩
  unfold transfer
  have hab : Integrable (fun z => light R 1.027 z - light R 1 z) := a.sub b
  have hbc : Integrable (fun z => light R 1 z - light R rho z) := b.sub c
  rw [integral_sub hab (hbc.const_mul factor),
    integral_sub a b,integral_const_mul,integral_sub b c,
    light_area R (by norm_num : (0:ℝ) < 1.027),light_area R rho_pos]
  have hh : 0 ≤ ∫ z, light R 1 z :=
    integral_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  unfold rho factor
  linarith only [hh]

lemma transfer_eq (R : Set ℂ) (z : ℂ) : transfer R z =
    if radial z ∈ R then
      if ‖z‖ < rho then 0 else if ‖z‖ < 1 then -factor else
        if ‖z‖ < 1.027 then 1 else 0
    else 0 := by
  simp only [transfer,light,Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply]
  by_cases he : radial z ∈ R
  · simp only [he,and_true,if_true]
    split_ifs <;> first | ring1 | linarith [rho_lt]
  · simp [he]

lemma transfer_nn (R : Set ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) : 0 ≤ transfer R z := by
  rw [transfer_eq]
  split_ifs <;> linarith [rho_lt]

lemma transfer_neg {R : Set ℂ} {z : ℂ} (h : transfer R z < 0) :
    radial z ∈ R ∧ rho ≤ ‖z‖ ∧ ‖z‖ < 1 ∧ transfer R z = -factor := by
  rw [transfer_eq] at h ⊢
  split_ifs at h ⊢ <;> first | linarith | exact ⟨by assumption,by linarith,by assumption,rfl⟩

lemma transfer_one {R : Set ℂ} {z : ℂ} (hl : 1 ≤ ‖z‖) (hu : ‖z‖ < 1.027)
    (he : radial z ∈ R) : transfer R z = 1 := by
  rw [transfer_eq,if_pos he,if_neg (by linarith [rho_lt] : ¬‖z‖ < rho),if_neg (not_lt.mpr hl),
    if_pos hu]

end Inaba13.Joint
