import Inaba13.Certificate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Inaba13.Short
open MeasureTheory Finset
open scoped Classical

/-- Pulling volume back to lattice coordinates changes it by a positive factor.
The factor is computed by integrating first along each horizontal line. -/
def basisMap : (ℝ × ℝ) ≃L[ℝ] ℂ := by
  let M : (ℝ × ℝ) →ₗ[ℝ] ℂ := {
    toFun := fun p => chart p.1 p.2
    map_add' := fun _ _ => chart_add _ _ _ _
    map_smul' := by
      intro a x
      apply Complex.ext <;> simp [chart] <;> ring }
  have bij : Function.Bijective M := by
    constructor
    · intro a b h
      have hh := congrArg Complex.im h
      change Real.sqrt 3*a.2 = Real.sqrt 3*b.2 at hh
      have hb := mul_left_cancel₀ (show Real.sqrt 3 ≠ 0 by positivity) hh
      have ha := congrArg Complex.re h
      change 2*a.1+a.2 = 2*b.1+b.2 at ha
      exact Prod.ext (by linarith) hb
    · intro z
      obtain ⟨a,b,h⟩ := chart_surj z
      exact ⟨(a,b),h⟩
  exact (LinearEquiv.ofBijective M bij).toContinuousLinearEquiv

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

local instance : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

lemma pull {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun p : ℝ × ℝ => f (chart p.1 p.2)) ∧
    (∫ p : ℝ × ℝ, f (chart p.1 p.2)) = (∫ z, f z)/(2*Real.sqrt 3) := by
  letI := basisMap.isAddHaarMeasure_map volume
  have hm : Integrable f (Measure.map basisMap volume) := by
    rw [Measure.isAddLeftInvariant_eq_smul (Measure.map basisMap volume) (volume : Measure ℂ)]
    exact hf.smul_measure_nnreal
  have hc := basisMap.continuous.measurable.aemeasurable (μ := volume)
  have hp : Integrable (fun p : ℝ × ℝ => f (chart p.1 p.2)) :=
    (integrable_map_measure hm.aestronglyMeasurable hc).mp hm
  refine ⟨hp,?_⟩
  let F (p : ℝ × ℝ) := f ⟨p.1,p.2⟩
  have hF : Integrable F := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mp hf
  have he : (∫ z, f z) = ∫ p, F p :=
    Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding F
  rw [he]
  rw [Measure.volume_eq_prod] at hp hF ⊢
  rw [integral_prod_symm _ hp,integral_prod_symm _ hF]
  have hline (y : ℝ) : (∫ x, f (chart x y)) = 2⁻¹ * ∫ x, F (x,Real.sqrt 3*y) := by
    have ht := Measure.integral_comp_mul_left (fun x => F (x+y,Real.sqrt 3*y)) 2
    rw [integral_add_right_eq_self (fun x => F (x,Real.sqrt 3*y)),
      abs_of_pos (by norm_num),smul_eq_mul] at ht
    exact ht
  simp_rw [hline]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => ∫ x, F (x,y)) (Real.sqrt 3),
    abs_of_pos (by positivity),smul_eq_mul]
  rw [div_eq_mul_inv,mul_inv]
  ring

def cube := (Set.Ioc (0:ℝ) 1) ×ˢ (Set.Ioc (0:ℝ) 1)
def idx (k : ℤ × ℤ) : ℝ × ℝ := (k.1,k.2)
def patch (k : ℤ × ℤ) := (fun p => p + idx k) ⁻¹' cube

lemma patch_meas (k) : MeasurableSet (patch k) :=
  (measurable_id.add measurable_const) (measurableSet_Ioc.prod measurableSet_Ioc)

lemma unique_patch {p : ℝ × ℝ} {k l : ℤ × ℤ} (hk : p ∈ patch k)
    (hl : p ∈ patch l) : k = l := by
  have he (x : ℝ) (a b : ℤ) (h1 : x+a ∈ Set.Ioc (0:ℝ) 1)
      (h2 : x+b ∈ Set.Ioc (0:ℝ) 1) : a=b := by
    have hh : (a:ℝ) < b+1 := by linarith [h1.2,h2.1]
    have hg : (b:ℝ) < a+1 := by linarith [h2.2,h1.1]
    have hh' : a < b+1 := by exact_mod_cast hh
    have hg' : b < a+1 := by exact_mod_cast hg
    omega
  exact Prod.ext (he p.1 k.1 l.1 hk.1 hl.1) (he p.2 k.2 l.2 hk.2 hl.2)

lemma patch_cover {p : ℝ × ℝ} (hp : ‖chart p.1 p.2‖ < 1.5) :
    ∃ k ∈ corners, p ∈ patch k := by
  let k := (1-⌈p.1⌉,1-⌈p.2⌉)
  have frac (x : ℝ) : x+((1-⌈x⌉ : ℤ):ℝ) ∈ Set.Ioc (0:ℝ) 1 := by
    push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one x],by linarith [Int.le_ceil x]⟩
  have he : p ∈ patch k := ⟨frac _,frac _⟩
  refine ⟨k,corner_mem (a := p.1+k.1) (b := p.2+k.2) he.1 he.2 ?_, he⟩
  rwa [chart_add,lat,add_sub_cancel_right]

theorem periodize_upper {f : ℂ → ℝ} (hf : Integrable f)
    (hneg : ∀ z, f z < 0 → ‖z‖ < 1.5) :
    (∫ p, ∑ k ∈ corners, f (chart p.1 p.2 - lat k) ∂square) ≤ (∫ z, f z)/(2*Real.sqrt 3) ∧
    Integrable (fun p => ∑ k ∈ corners, f (chart p.1 p.2 - lat k)) square := by
  let g (p : ℝ × ℝ) := f (chart p.1 p.2)
  obtain ⟨hi,hb⟩ := pull hf
  have hi' : Integrable g := hi
  have hx (k : ℤ × ℤ) (p : ℝ × ℝ) :
      f (chart p.1 p.2 - lat k) = g (p-idx k) := by
    have ht : chart p.1 p.2 - lat k = chart (p.1-k.1) (p.2-k.2) := by
      rw [sub_eq_iff_eq_add,lat,← chart_add,sub_add_cancel,sub_add_cancel]
    rw [ht]; rfl
  have heq : square = volume.restrict cube := by
    unfold cube square uniform
    rw [Measure.prod_restrict, Measure.volume_eq_prod ℝ ℝ]
  simp_rw [hx]
  have hcomp (k) (_ : k ∈ corners) : Integrable (fun p => g (p-idx k)) square := by
    rw [heq]
    exact (hi'.comp_sub_right (idx k)).mono_measure Measure.restrict_le_self
  refine ⟨?_,integrable_finset_sum _ hcomp⟩
  rw [integral_finset_sum _ hcomp]
  have hs' (k : ℤ × ℤ) : (∫ p, g (p-idx k) ∂square) =
      ∫ p, (patch k).indicator g p := by
    rw [heq, ← integral_indicator (show MeasurableSet cube from
      measurableSet_Ioc.prod measurableSet_Ioc),← integral_sub_right_eq_self
        (μ := volume) ((patch k).indicator g) (idx k)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [Set.indicator_apply,patch,Set.mem_preimage,sub_add_cancel]
  simp_rw [hs']
  have hh (k) (_ : k ∈ corners) := hi'.indicator (patch_meas k)
  rw [← integral_finset_sum corners hh]
  apply le_trans _ hb.le
  apply integral_mono (integrable_finset_sum _ hh) hi'
  intro p
  dsimp only
  by_cases hc : ∃ k ∈ corners, p ∈ patch k
  · obtain ⟨k,hk,hp⟩ := hc
    rw [sum_eq_single_of_mem k hk (fun l _ h => Set.indicator_of_notMem
      (fun hl => h (unique_patch hl hp)) g),Set.indicator_of_mem hp]
  · push_neg at hc
    rw [sum_eq_zero (fun k hk => Set.indicator_of_notMem (hc k hk) g)]
    by_contra! hn
    obtain ⟨k,hk,hpk⟩ := patch_cover (p := p) (hneg _ hn)
    exact hc k hk hpk

theorem periodize_nonpos {f : ℂ → ℝ} (hf : Integrable f) (hs : (∫ z, f z) ≤ 0)
    (hneg : ∀ z, f z < 0 → ‖z‖ < 1.5) :
    (∫ p, ∑ k ∈ corners, f (chart p.1 p.2 - lat k) ∂square) ≤ 0 ∧
    Integrable (fun p => ∑ k ∈ corners, f (chart p.1 p.2 - lat k)) square := by
  obtain ⟨hb,hi⟩ := periodize_upper hf hneg
  exact ⟨hb.trans (div_nonpos_of_nonpos_of_nonneg hs (by positivity)),hi⟩

end Inaba13.Short
