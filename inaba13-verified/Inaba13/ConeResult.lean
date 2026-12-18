import Inaba13.ConeData
import Inaba13.ConeBound

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000


theorem Verified.sound {v : Box} (h : Verified v) : ValidBox v := by
  induction h with
  | leaf _ _ _ _ _ _ he => exact box_bound he
  | splitJ m _ _ ih ik =>
    intro j i hv
    rcases le_total j (m:ℝ) with h|h
    · exact ih j i ⟨⟨hv.j.1,h⟩,hv.i⟩
    · exact ik j i ⟨⟨h,hv.j.2⟩,hv.i⟩
  | splitI m _ _ ih ik =>
    intro j i hv
    rcases le_total i (m:ℝ) with h|h
    · exact ih j i ⟨hv.j,⟨hv.i.1,h⟩⟩
    · exact ik j i ⟨hv.j,⟨h,hv.i.2⟩⟩

lemma fold_sign {n : ℂ} (hn : Axis n) (v : ℂ) :
    envelopeMean v eps =
    envelopeMean (-⟨U n (-v), |V n (-v)|⟩) eps := by
  have h : envelopeMean v eps = envelopeMean (-localC n (-v)) eps := by
    have he := (axis_act hn).mean (-localC n (-v)) eps
    rw [mul_neg,local_eq hn,neg_neg] at he
    exact he
  rw [h]
  rcases le_total 0 (V n (-v)) with hp|hp
  · rw [abs_of_nonneg hp]
    rfl
  · rw [abs_of_nonpos hp,← mirror.mean (-localC n (-v)) eps]
    congr 1

lemma fold_to_box {v : ℂ} (hc : 1/128 ≤ ‖v‖) (hd : ‖v‖ ≤ 1/16) :
    ∃ j i, InBox ⟨110,1024,0,5462⟩ j i ∧ ‖model j i‖ = ‖v‖ ∧
      envelopeMean v eps = envelopeMean (model j i) eps := by
  obtain ⟨n,hn,hmax⟩ := exists_max_image axes (fun n => U n (-v)) ⟨A,by simp [axes]⟩
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := adjacent (mem_axes.mp hn) (-v)
  let x := U n (-v)
  let y := |V n (-v)|
  have h₃ : Real.sqrt 3*y ≤ x := by
    have ha' := hmax a (mem_axes.mpr ha)
    have hb' := hmax b (mem_axes.mpr hb)
    unfold x y
    rcases le_total 0 (V n (-v)) with h|h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have hy : 0 ≤ y := abs_nonneg _
  have hx := (show 0 ≤ Real.sqrt 3*y by positivity).trans h₃
  have h₄ : 3*y^2 ≤ x^2 := by
    rw [← rt,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₃ 2
  have he : x^2+y^2 = ‖v‖^2 := by
    unfold x y
    rw [sq_abs,uv (mem_axes.mp hn).unit,norm_neg]
  have hx₁ : 110 ≤ 16384*x := by nlinarith
  have hx₂ : 16384*x ≤ 1024 := by nlinarith [sq_nonneg y]
  have hp : 0 < x := by linarith
  let j := 16384*x
  let i := 16384*y/(Real.sqrt 3*x)
  have hi : i ≤ 5462 := by
    unfold i
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg 3)
    rw [← mul_assoc,← sq,rt] at hh
    linarith [show 0 ≤ Real.sqrt 3*x by positivity]
  have hm : model j i = -(⟨x,y⟩ : ℂ) := by
    unfold model i j
    congr 1
    apply Complex.ext <;> dsimp <;> field_simp
  refine ⟨j,i,⟨?_,?_⟩,?_,?_⟩
  · norm_num only [Int.cast_ofNat]
    exact ⟨hx₁,hx₂⟩
  · norm_num only [Int.cast_zero,Int.cast_ofNat]
    exact ⟨by unfold i; positivity,hi⟩
  · rw [hm,norm_neg]
    have hs : ‖(⟨x,y⟩ : ℂ)‖^2 = ‖v‖^2 := by rw [ns]; exact he
    nlinarith [norm_nonneg (⟨x,y⟩ : ℂ),norm_nonneg v]
  · rw [hm]
    exact fold_sign (mem_axes.mp hn) v

/-- A uniform pointwise bound. There is no angular grid or radial
quadrature hypothesis on this interval. -/
theorem cell {v : ℂ} (hc : 1/128 ≤ ‖v‖) (hd : ‖v‖ ≤ 1/16) : cellCorrection v ≤ 0.0129 := by
  obtain ⟨j,i,hv,he,hm⟩ := fold_to_box hc hd
  apply (cell_le_envelope (c := v) (δ := eps) (by simpa using eps_pos.le)).trans
  rw [hm]
  exact certified.sound j i hv (by rwa [he]) (by rwa [he])

theorem circle {r : ℝ} (hc : 1/128 ≤ r) (hd : r ≤ 1/16) : circleCorrection r ≤ 0.0129 := by
  have hi : Integrable (fun t => cellCorrection (rot t * (r:ℂ))) uniform := by
    simp_rw [cellCorrection_eq]
    exact (cellMean_integrable r).sub (integrable_const _)
  have hh (t : ℝ) : cellCorrection (rot t * (r:ℂ)) ≤ 0.0129 := by
    have h : ‖rot t * (r:ℂ)‖ = r := by
      rw [norm_mul,rot_norm,Complex.norm_real,Real.norm_of_nonneg (by linarith),one_mul]
    exact cell (by rwa [h]) (by rwa [h])
  apply (integral_mono hi (integrable_const _) hh).trans
  norm_num [integral_const, Measure.real]

end Inaba13.Cone
