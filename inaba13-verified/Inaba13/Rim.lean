import Inaba13.Repetitions

/-!
Quantitative room at the boundary. A ring of thickness 10⁻¹⁰ around
the inner edge of a unit circle has very small probability for one point.
We use an enclosing square for the unit disk to avoid evaluating π.
-/
noncomputable section
namespace Inaba13.Margin
open MeasureTheory Short Joint Finset
open scoped Classical
set_option maxHeartbeats 1100000

def radius : ℝ := 1 - 1/10000000000
lemma positive : 0 < radius := by norm_num [radius]
lemma smaller : radius < 1 := by norm_num [radius]

def ringFn (z : ℂ) := light Set.univ 1 z - light Set.univ radius z

lemma ring_eq (z : ℂ) :
    ringFn z = if radius ≤ ‖z‖ ∧ ‖z‖ < 1 then 1 else 0 := by
  simp only [ringFn,light,Set.indicator_apply,Set.mem_setOf_eq,Set.mem_univ,and_true,Pi.one_apply]
  by_cases hr : ‖z‖ < radius
  · simp [hr,hr.trans smaller,not_le.mpr hr]
  · by_cases ht : ‖z‖ < 1 <;> simp [hr,ht,le_of_not_gt hr]

lemma ring_nn (z : ℂ) : 0 ≤ ringFn z := by rw [ring_eq]; split <;> norm_num

lemma ring_size : Integrable ringFn ∧ (∫ z, ringFn z) ≤ 0.0000000008 := by
  have ha := light_int (R := Set.univ) MeasurableSet.univ 1
  have hb := light_int (R := Set.univ) MeasurableSet.univ radius
  have hbox := box_mass (n := (1:ℂ)) norm_one (show (-1:ℝ) ≤ 1 by norm_num)
    (show (-1:ℝ) ≤ 1 by norm_num)
  have hunit : (∫ z, light Set.univ 1 z) ≤ 4 := by
    apply le_trans (integral_mono ha hbox.1 ?_)
    · rw [hbox.2]; norm_num
    intro z
    simp only [light,Set.indicator_apply,Set.mem_setOf_eq,Set.mem_univ,and_true,Pi.one_apply]
    split
    · next hz =>
      obtain ⟨h₁,h₂⟩ := uv_le (n := (1:ℂ)) norm_one z
      exact le_of_eq (if_pos ⟨abs_le.mp (h₁.trans hz.le),abs_le.mp (h₂.trans hz.le)⟩).symm
    · exact box_nn ..
  refine ⟨ha.sub hb,?_⟩
  unfold ringFn
  rw [integral_sub ha hb,light_area Set.univ positive]
  unfold radius
  linarith only [hunit]

def rim : Set ℂ := {z | radius ≤ gap z ∧ gap z < 1}
def loss : ℂ → ℝ := rim.indicator 1

lemma rim_meas : MeasurableSet rim :=
  (measurableSet_le measurable_const gap_cont.measurable).inter
    (measurableSet_lt gap_cont.measurable measurable_const)

lemma loss_add (z : ℂ) (k) : loss (z+lat k) = loss z := by
  simp only [loss,rim,Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply,gap_add]

lemma loss_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Measurable f) : Integrable (fun u => loss (f u)) μ :=
  (integrable_const (μ := μ) (1:ℝ)).indicator (hf rim_meas)

lemma cost (c : ℂ) : (∫ p : ℝ × ℝ, loss (c+chart p.1 p.2) ∂square) ≤ 0.00000000024 := by
  have hi := loss_int (μ := square) chart_cont.measurable
  rw [periodic_mean loss loss_add c (loss_int (measurable_const.add chart_cont.measurable)) hi]
  obtain ⟨ha,hb⟩ := periodize_upper ring_size.1
    (fun z hz => (not_lt.mpr (ring_nn z) hz).elim)
  refine le_trans (integral_mono_ae hi hb ?_) (ha.trans ?_)
  · have hbox : ∀ᵐ p : ℝ × ℝ ∂square, p ∈ cube := by
      unfold square uniform cube
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hbox] with p hp
    let z := chart p.1 p.2
    change loss z ≤ ∑ k ∈ corners, ringFn (z-lat k)
    unfold loss
    by_cases he : z ∈ rim
    · rw [Set.indicator_of_mem he,Pi.one_apply]
      obtain ⟨k,hk⟩ := nearest z
      have h : radius ≤ ‖z-lat k‖ ∧ ‖z-lat k‖ < 1 := by rw [← hk]; exact he
      have hm : k ∈ corners := corner_mem hp.1 hp.2 (h.2.trans (by norm_num))
      refine le_trans ?_ (single_le_sum (f := fun k => ringFn (z-lat k)) (fun _ _ => ring_nn _) hm)
      change 1 ≤ ringFn (z-lat k)
      rw [ring_eq,if_pos h]
    · rw [Set.indicator_of_notMem he]
      exact sum_nonneg fun _ _ => ring_nn _
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt 3)).mpr
    linarith only [ring_size.2,show 1.731 ≤ Real.sqrt 3 from Real.le_sqrt_of_sq_le (by norm_num)]

lemma point (x : ℂ) : (∫ u, loss (place u x) ∂sample) ≤ 0.00000000024 := by
  have hi := loss_int (μ := sample) (place_cont x).measurable
  unfold sample at hi ⊢
  rw [integral_prod _ hi]
  apply (integral_mono hi.integral_prod_left (integrable_const _) (fun t => cost (rot t*x))).trans
  simp [integral_const,Measure.real]

end Inaba13.Margin
