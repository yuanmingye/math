import Inaba13.Wedges

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/-- x measures distance along the side normal. t is the signed slope
scaled by √3. The Jacobian factor is x/√3. -/
def ray (n c : ℂ) (δ x t : ℝ) :=
  x * localCost n c δ (x,x/Real.sqrt 3*t)

def slice (n c : ℂ) (δ t : ℝ) := ∫ x in Set.Icc (0:ℝ) 1, ray n c δ x t

def total (c : ℂ) (δ : ℝ) :=
  ∑ n ∈ axes, ∫ t in Set.Icc (-1:ℝ) 1, slice n c δ t

lemma xy_cont (n : ℂ) : Continuous (xy n) := by
  have he : xy n = fun p => n*((p.1:ℂ) + p.2*Complex.I) := by
    funext p
    unfold xy
    congr 1
    apply Complex.ext <;> simp
  rw [he]
  fun_prop

lemma local_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → ℝ × ℝ} (hp : Measurable p) (n c : ℂ) (δ : ℝ) :
    Integrable (fun a => localCost n c δ (p a)) μ :=
  (envelope_integrable_of_measurable ((xy_cont n).measurable.comp hp) c δ).add
    (integrable_const 1)

lemma piece_int (n c : ℂ) (δ : ℝ) : Integrable (piece n c δ) := by
  letI : IsFiniteMeasure (volume.restrict triangle) := ⟨by
    rw [Measure.restrict_apply_univ]; exact tri_fin.lt_top⟩
  exact (integrable_indicator_iff tri_meas).mpr
    (local_int (μ := volume.restrict triangle) measurable_id n c δ)

lemma ray_int (n c : ℂ) (δ : ℝ) :
    Integrable (Function.uncurry (ray n c δ))
      ((volume.restrict (Set.Icc 0 1)).prod (volume.restrict (Set.Icc (-1) 1))) := by
  rw [Measure.prod_restrict]
  letI : IsFiniteMeasure (((volume : Measure ℝ).prod volume).restrict
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1)) := by
    rw [← Measure.prod_restrict]; infer_instance
  let p (u : ℝ × ℝ) := (u.1,u.1/Real.sqrt 3*u.2)
  have hp : Measurable p := by unfold p; fun_prop
  apply Integrable.bdd_mul' (c := 1) (local_int hp n c δ) measurable_fst.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with u hu
  rw [Real.norm_of_nonneg hu.1.1]
  exact hu.1.2

lemma slice_int (n c : ℂ) (δ : ℝ) :
    IntegrableOn (slice n c δ) (Set.Icc (-1:ℝ) 1) :=
  (ray_int n c δ).integral_prod_right

lemma cross_section (n c : ℂ) (δ x : ℝ) :
    (∫ y, piece n c δ (x,y)) =
      (Set.Icc 0 1).indicator (fun a =>
        (Real.sqrt 3)⁻¹ * ∫ t in Set.Icc (-1:ℝ) 1, ray n c δ a t) x := by
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · have hf : (fun y => piece n c δ (x,y)) =
        (Set.Icc (-(x/Real.sqrt 3)) (x/Real.sqrt 3)).indicator
          (fun y => localCost n c δ (x,y)) := by
      ext y
      simp only [piece,triangle,Set.indicator_apply,Set.mem_setOf_eq,hx,true_and]
    rw [hf,integral_indicator measurableSet_Icc,Set.indicator_of_mem hx]
    have hh := intervalIntegral.smul_integral_comp_mul_left (a := (-1:ℝ)) (b := 1)
      (fun y => localCost n c δ (x,y)) (x/Real.sqrt 3)
    have hp : 0 ≤ x/Real.sqrt 3 := div_nonneg hx.1 (by positivity)
    rw [mul_neg_one,mul_one,smul_eq_mul,intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc] at hh
    unfold ray
    rw [integral_const_mul,← hh]
    ring
  · simp only [piece,triangle,Set.indicator_apply,Set.mem_setOf_eq,hx,false_and,if_false,
      integral_zero]

theorem piece_integral (n c : ℂ) (δ : ℝ) :
    (∫ p, piece n c δ p) =
      (Real.sqrt 3)⁻¹ * ∫ t in Set.Icc (-1:ℝ) 1, slice n c δ t := by
  have hi := piece_int n c δ
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [cross_section]
  rw [integral_indicator measurableSet_Icc,integral_const_mul,integral_integral_swap (ray_int n c δ)]
  rfl

theorem tile_integral (c : ℂ) (δ : ℝ) :
    Mass (tile c δ) ((Real.sqrt 3)⁻¹ * total c δ) := by
  have hh (n) (hn : n ∈ axes) :
      Mass (fun z => piece n c δ (U n z,V n z))
        ((Real.sqrt 3)⁻¹ * ∫ t in Set.Icc (-1:ℝ) 1, slice n c δ t) :=
    Mass.turn ⟨piece_int n c δ,piece_integral n c δ⟩ (mem_axes.mp hn).unit
  have hi (n) (hn : n ∈ axes) := (hh n hn).1
  refine ⟨integrable_finset_sum axes hi,?_⟩
  unfold tile total
  rw [integral_finset_sum axes hi,Finset.mul_sum]
  exact sum_congr rfl fun n hn => (hh n hn).2

theorem mean_upper (c : ℂ) (δ : ℝ) : envelopeMean c δ + 1 ≤ total c δ / 6 := by
  obtain ⟨hi,he⟩ := tile_integral c δ
  obtain ⟨hu,hj⟩ := periodize_upper hi (fun z hz => absurd hz (tile_nn c δ z).not_gt)
  rw [he,show (Real.sqrt 3)⁻¹ * total c δ / (2*Real.sqrt 3) = total c δ/6 by
    field_simp; nlinarith only [congrArg (fun s => total c δ * s) rt]] at hu
  apply le_trans _ hu
  have hbox : ∀ᵐ p ∂square, p ∈ cube := by
    unfold square uniform
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have he' : (∫ _ : ℝ × ℝ, (1:ℝ) ∂square) = 1 := by simp [Measure.real]
  unfold envelopeMean
  rw [← he',← integral_add (envelope_integrable _ _) (integrable_const _)]
  apply integral_mono_ae ((envelope_integrable c δ).add (integrable_const _)) hj
  filter_upwards [hbox] with p hp
  exact tile_bound hp.1 hp.2 _ _

end Inaba13.Area
