import Inaba13.Periodize

noncomputable section
namespace Inaba13.Short
open MeasureTheory Finset
open scoped Classical

def U (n z : ℂ) : ℝ := n.re*z.re + n.im*z.im
def V (n z : ℂ) : ℝ := n.re*z.im - n.im*z.re

lemma ns (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma uv {n : ℂ} (hn : ‖n‖ = 1) (z : ℂ) :
    U n z ^ 2 + V n z ^ 2 = ‖z‖^2 := by
  have he := ns n
  rw [hn] at he
  rw [ns z]
  unfold U V
  linear_combination (z.re^2 + z.im^2) * he.symm

lemma uv_le {n : ℂ} (hn : ‖n‖ = 1) (z : ℂ) :
    |U n z| ≤ ‖z‖ ∧ |V n z| ≤ ‖z‖ := by
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [norm_nonneg z,uv hn z,sq_nonneg (V n z),sq_nonneg (U n z)]

lemma uvmap {n : ℂ} (hn : ‖n‖ = 1) :
    MeasurePreserving (fun z => (U n z,V n z)) ∧
    MeasurableEmbedding (fun z => (U n z,V n z)) := by
  let M : ℂ →ₗᵢ[ℝ] ℂ := {
    toFun := fun z => ⟨U n z,V n z⟩
    map_add' := by intros; apply Complex.ext <;> simp [U,V] <;> ring
    map_smul' := by intros; apply Complex.ext <;> simp [U,V] <;> ring
    norm_map' := by
      intro z
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [ns]; exact uv hn z }
  have hsur : Function.Surjective M := by
    intro z
    refine ⟨n*z, ?_⟩
    have he := ns n
    rw [hn] at he
    change (⟨U n (n*z),V n (n*z)⟩ : ℂ) = z
    apply Complex.ext <;> simp [U,V]
    · linear_combination z.re * he.symm
    · linear_combination z.im * he.symm
  let E := LinearIsometryEquiv.ofSurjective M hsur
  exact ⟨Complex.volume_preserving_equiv_real_prod.comp E.measurePreserving,
    Complex.measurableEquivRealProd.measurableEmbedding.comp
      E.toHomeomorph.measurableEmbedding⟩

def Mass {X : Type} [MeasureSpace X] (f : X → ℝ) (a : ℝ) :=
  Integrable f ∧ (∫ z, f z) = a

lemma Mass.add {f g : ℂ → ℝ} {a b : ℝ} (hf : Mass f a) (hg : Mass g b) :
    Mass (fun z => f z + g z) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

lemma Mass.turn {n : ℂ} {f : ℝ × ℝ → ℝ} {a : ℝ} (hf : Mass f a) (hn : ‖n‖ = 1) :
    Mass (fun z => f (U n z,V n z)) a :=
  ⟨((uvmap hn).1.integrable_comp hf.1.aestronglyMeasurable).mpr hf.1,
   ((uvmap hn).1.integral_comp (uvmap hn).2 f).trans hf.2⟩

def box (n : ℂ) (a b c d : ℝ) (z : ℂ) : ℝ :=
  if U n z ∈ Set.Icc a b ∧ V n z ∈ Set.Icc c d then 1 else 0

lemma box_nn (n : ℂ) (a b c d : ℝ) (z) : 0 ≤ box n a b c d z := by
  unfold box; split <;> norm_num

lemma box_mass {n : ℂ} (hn : ‖n‖ = 1) {a b c d : ℝ} (hx : a ≤ b) (hy : c ≤ d) :
    Mass (box n a b c d) ((b-a)*(d-c)) := by
  let S := Set.Icc a b ×ˢ Set.Icc c d
  have hs : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hf : Mass (S.indicator 1) ((b-a)*(d-c)) := by
    refine ⟨(integrable_indicator_iff hs).mpr (integrableOn_const
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne), ?_⟩
    rw [integral_indicator_one hs,Measure.volume_eq_prod,measureReal_prod_prod,
      Real.volume_real_Icc,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hx),
      max_eq_left (sub_nonneg.mpr hy)]
  convert hf.turn hn using 1
  ext z
  simp only [box,Set.indicator_apply, Pi.one_apply,S,Set.mem_prod]

def triSet : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 1.027 1.145 ∧ |p.2| ≤ 1.73 * (1.145-p.1)}

def tri (n z : ℂ) : ℝ := triSet.indicator 1 (U n z, V n z)

lemma tri_mass {n : ℂ} (hn : ‖n‖ = 1) : Mass (tri n) 0.02408852 := by
  have hm : MeasurableSet triSet := (measurable_fst measurableSet_Icc).inter
    (measurableSet_le (f := fun p : ℝ × ℝ => |p.2|) (g := fun p => 1.73 * (1.145-p.1))
      continuous_snd.abs.measurable (by fun_prop))
  have hb : triSet ⊆ Set.Icc 1.027 1.145 ×ˢ Set.Icc (-1:ℝ) 1 := by
    intro p hp
    have h := abs_le.mp hp.2
    exact ⟨hp.1,by constructor <;> linarith [hp.1.1,h.1,h.2]⟩
  have hi : Integrable (triSet.indicator (1 : ℝ × ℝ → ℝ)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const
     (measure_mono hb |>.trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne)
  suffices Mass (triSet.indicator 1) 0.02408852 from this.turn hn
  refine ⟨hi,?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have hsec (x : ℝ) : (∫ y, triSet.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
      (Set.Icc 1.027 1.145).indicator (fun x => 3.46 * (1.145 - x)) x := by
    by_cases hx : x ∈ Set.Icc (1.027:ℝ) 1.145
    · let w := 1.73 * (1.145-x)
      have hw : 0 ≤ w := by unfold w; linarith [hx.2]
      have he : (fun y => triSet.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
          (Set.Icc (-w) w).indicator 1 := by
        ext y
        simp only [triSet, Set.indicator_apply,Set.mem_setOf_eq,hx, true_and,Pi.one_apply]
        simp [abs_le,w]
      rw [he,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc,
        max_eq_left (by linarith), Set.indicator_of_mem hx]
      unfold w; ring
    · simp only [triSet,Set.indicator_apply,Set.mem_setOf_eq,hx,false_and,if_false,
        integral_zero]
  simp_rw [hsec]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1.027:ℝ) ≤ 1.145),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
        intervalIntegrable_const ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id]
  norm_num

end Inaba13.Short
