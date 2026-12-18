import Inaba13.PrizeShift
import Mathlib.Analysis.Real.Pi.Bounds

/-! The marginal probability for one point. Integrate vertical chords of the
open disk and use disjointness of the lattice translates. This estimate is
useful for configurations that split into more than one component. -/
noncomputable section
namespace Inaba13.Disks
open MeasureTheory Short Joint Finset
open scoped Classical
set_option maxHeartbeats 1300000

theorem unit_area : (∫ z, light Set.univ 1 z) = Real.pi := by
  let F (p : ℝ × ℝ) := light Set.univ 1 ⟨p.1,p.2⟩
  have hi : Integrable F := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mp
      (light_int (R := Set.univ) MeasurableSet.univ 1)
  have he : (∫ z, light Set.univ 1 z) = ∫ p, F p :=
    Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding F
  rw [he]
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have sec (x : ℝ) : (∫ y, F (x,y)) =
      (Set.Icc (-1:ℝ) 1).indicator (fun x => 2*Real.sqrt (1-x^2)) x := by
    let h := Real.sqrt (1-x^2)
    have hc (y : ℝ) : ‖(⟨x,y⟩:ℂ)‖ < 1 ↔ y ∈ Set.Ioo (-h) h := by
      change _ ↔ -Real.sqrt (1-x^2) < y ∧ y < Real.sqrt (1-x^2)
      rw [← abs_lt,Real.lt_sqrt (abs_nonneg _),sq_abs]
      have hn := ns (⟨x,y⟩:ℂ)
      change ‖(⟨x,y⟩:ℂ)‖^2 = x^2 + y^2 at hn
      constructor <;> intro h' <;> nlinarith [norm_nonneg (⟨x,y⟩:ℂ)]
    have hf : (fun y => F (x,y)) = (Set.Ioo (-h) h).indicator 1 := by
      ext y
      simp only [F,light,Set.indicator_apply,Set.mem_setOf_eq,Set.mem_univ,and_true,hc]
      rfl
    rw [hf,integral_indicator_one measurableSet_Ioo,Real.volume_real_Ioo,
      max_eq_left (by unfold h; linarith [Real.sqrt_nonneg (1-x^2)])]
    by_cases hx : x ∈ Set.Icc (-1:ℝ) 1
    · rw [Set.indicator_of_mem hx]; unfold h; ring
    rw [Set.indicator_of_notMem hx]
    have hh : 1-x^2 ≤ 0 := by
      simp only [Set.mem_Icc,not_and_or,not_le] at hx
      rcases hx with hl|hl <;> nlinarith
    unfold h; rw [Real.sqrt_eq_zero_of_nonpos hh]; ring
  simp_rw [sec]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_const_mul,integral_sqrt_one_sub_sq]
  ring

variable (radius : ℝ)

def hit (z : ℂ) := ({x : ℂ | gap x < radius} : Set ℂ).indicator (1 : ℂ → ℝ) z

lemma hit_add (z : ℂ) (k) : hit radius (z+lat k) = hit radius z := by
  simp only [hit,Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply,gap_add]

lemma hit_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Measurable f) : Integrable (fun u => hit radius (f u)) μ :=
  (integrable_const (μ := μ) (1:ℝ)).indicator
    (hf (measurableSet_lt gap_cont.measurable measurable_const))

lemma disk_sum (smaller : radius ≤ 1) (z : ℂ) : (∑ k ∈ corners, light Set.univ radius (z-lat k)) ≤ hit radius z := by
  by_cases h : ∃ k ∈ corners, ‖z-lat k‖ < radius
  · obtain ⟨k,hk,h⟩ := h
    have hu : z ∈ {x : ℂ | gap x < radius} := (gap_le _ k).trans_lt h
    have un (l) (_ : l ∈ corners) (hne : l ≠ k) : light Set.univ radius (z-lat l) = 0 := by
      apply Set.indicator_of_notMem
      intro hl
      have ht := dist_triangle (lat l) z (lat k)
      rw [dist_comm _ z,dist_eq_norm z,dist_eq_norm z] at ht
      linarith [hl.1,lat_separated hne,smaller]
    unfold hit
    rw [sum_eq_single_of_mem k hk un,Set.indicator_of_mem hu]
    unfold light
    rw [Set.indicator_of_mem (show z-lat k ∈ {z : ℂ | ‖z‖ < radius ∧ radial z ∈ Set.univ}
      from ⟨h,Set.mem_univ _⟩)]
    exact le_rfl
  rw [sum_eq_zero (f := fun k => light Set.univ radius (z-lat k)) (fun k hk => Set.indicator_of_notMem
    (show z-lat k ∉ {w : ℂ | ‖w‖ < radius ∧ radial w ∈ Set.univ} from
      fun hw => h ⟨k,hk,hw.1⟩) _)]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem hit_shift (positive : 0 < radius) (smaller : radius ≤ 1) (c : ℂ) :
    radius^2*Real.pi/(2*Real.sqrt 3) ≤ ∫ p : ℝ × ℝ, hit radius (c+chart p.1 p.2) ∂square := by
  have hj := hit_int radius (μ := square) chart_cont.measurable
  rw [periodic_mean (hit radius) (hit_add radius) c (hit_int radius (measurable_const.add chart_cont.measurable)) hj]
  have hd := light_int (R := Set.univ) MeasurableSet.univ radius
  obtain ⟨ha,hb⟩ := periodize_upper (f := fun z => -light Set.univ radius z) hd.neg (by
    intro z hz
    by_contra! h
    have tt : ¬‖z‖ < radius := by linarith [smaller]
    simp [light,tt] at hz)
  have hg := integral_mono hj.neg hb (fun p => by
    simp only [Pi.neg_apply,sum_neg_distrib,neg_le_neg_iff]
    exact disk_sum radius smaller _)
  have ht := hg.trans ha
  simp only [Pi.neg_apply,integral_neg,neg_div,neg_le_neg_iff,light_area Set.univ positive,unit_area] at ht
  exact ht

end Inaba13.Disks
