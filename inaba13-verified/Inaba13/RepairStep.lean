import Inaba13.RepairRisk

/-!
A successful trial either needs no change or uses one common translation,
anchored at a point with maximal nearest-lattice distance.  In particular
it does not require an independent search for a good translation.
-/
noncomputable section
namespace Inaba13.Repair
open MeasureTheory Joint Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] (x : ι → ℂ)

def target (i : ι) (k : ℤ × ℤ) : ℂ :=
  (rho:ℂ) * radial (x i-lat k)

def valid (i : ι) (k : ℤ × ℤ) : Prop :=
  1 ≤ gap (x i) ∧ gap (x i) < 1.027 ∧ (∀ j, gap (x j) ≤ gap (x i)) ∧
  gap (x i) = ‖x i - lat k‖ ∧
  ∀ j ∈ others i, gap (target x i k + rel x i j) < rho

def ready : Prop := (∀ j, gap (x j) ≤ rho) ∨ ∃ i k, valid x i k

lemma ready_meas {X : Type*} [MeasurableSpace X] {p : X → ι → ℂ}
    (h : ∀ i, Measurable (fun u => p u i)) : MeasurableSet {u | ready (p u)} := by
  have hg (i) := gap_cont.measurable.comp (h i)
  unfold ready
  rw [Set.setOf_or,Set.setOf_forall,Set.setOf_exists]
  refine (MeasurableSet.iInter fun j => measurableSet_le (hg j) measurable_const).union ?_
  apply MeasurableSet.iUnion
  intro i
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro k
  have hm : MeasurableSet {u | ∀ j, gap (p u j) ≤ gap (p u i)} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hg j) (hg i)
  have ht : Measurable (fun u => target (p u) i k) :=
    measurable_const.mul (radial_meas.comp ((h i).sub measurable_const))
  have hj : MeasurableSet {u | ∀ j ∈ others i, gap (target (p u) i k + rel (p u) i j) < rho} := by
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro j
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt
      (gap_cont.measurable.comp (ht.add ((h j).sub (h i)))) measurable_const
  exact (measurableSet_le measurable_const (hg i)).inter
    ((measurableSet_lt (hg i) measurable_const).inter (hm.inter
      ((measurableSet_eq_fun (hg i) ((h i).sub measurable_const).norm).inter hj)))

/-- Keep the original position or move the maximizer to ρ on the ray
from a nearest lattice point. The change has length below 0.027001. -/
theorem move (h : ready x) : ∃ d : ℂ, ‖d‖ < 0.027001 ∧ ∀ j, gap (x j+d) ≤ rho := by
  rcases h with h|⟨i,k,hl,hu,_,hk,hs⟩
  · exact ⟨0,by norm_num,by simpa using h⟩
  let z := x i - lat k
  have hp : 0 < ‖z‖ := by unfold z; linarith
  have ht : ‖target x i k‖ = rho := by
    unfold target
    rw [norm_mul,radial_unit hp,Complex.norm_real,Real.norm_of_nonneg rho_pos.le,mul_one]
  refine ⟨target x i k - z,?_,fun j => ?_⟩
  · have he : target x i k - z = ((rho - ‖z‖ : ℝ):ℂ) * radial z := by
      rw [Complex.ofReal_sub,sub_mul,radial_mul hp]
      rfl
    have hl' : rho - ‖z‖ < 0 := by unfold z; linarith [rho_lt]
    rw [he,norm_mul,radial_unit hp,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hl']
    unfold z rho
    linarith
  · rw [show x j + (target x i k - z) = target x i k + rel x i j + lat k by
          unfold z rel; ring, gap_add]
    by_cases he : j = i
    · subst j
      rw [rel,sub_self,add_zero]
      exact (gap_le _ 0).trans (by rw [lat_zero,sub_zero,ht])
    exact (hs j ((mem_others i j).mpr he)).le

theorem low (hm : Fintype.card ι ≤ 13) (z : ℂ)
    (ht : totalScore (fun i => x i+z) < ((Fintype.card ι - 1 : ℕ) : ℝ))
    (hn : ∀ i, x i+z ∉ trouble (rel x i) i) : ready (fun i => x i+z) := by
  let y (i : ι) := x i+z
  by_cases he : ∀ j, gap (y j) ≤ rho
  · exact Or.inl he
  push_neg at he
  obtain ⟨l,hl⟩ := he
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ (fun i => gap (y i)) ⟨l,mem_univ _⟩
  have hmax' (j : ι) := hmax j (mem_univ _)
  obtain ⟨k,hk⟩ := nearest (y i)
  have hr : 1 ≤ gap (y i) := by
    by_contra! h
    apply hn i
    refine ⟨k,Or.inl ?_⟩
    change rho ≤ ‖y i-lat k‖ ∧ ‖y i-lat k‖ < 1
    rw [← hk]
    exact ⟨hl.le.trans (hmax' l),h⟩
  have hrow (j : ι) : gap (y i + (y j - y i)) ≤ gap (y i) := by
    rw [add_sub_cancel]
    exact hmax' j
  have hlt : (∑ j ∈ others i, score (y i) (y j-y i)) < ((Fintype.card ι - 1 : ℕ):ℝ) :=
    (single_le_sum (f := fun i => ∑ j ∈ others i, score (y i) (y j-y i))
      (fun _ _ => sum_nonneg fun _ _ => (score_range _ _).1) hi).trans_lt ht
  have hnear : ¬79/75 < gap (y i)^2 := by
    intro hfar
    simp only [score,if_pos (hrow _),if_pos hfar,sum_const,others_card,
      nsmul_eq_mul,mul_one,lt_self_iff_false] at hlt
  have hu : gap (y i) < 1.027 := by nlinarith
  have hev (j : ι) : y j-y i = rel x i j := by unfold rel y; ring
  have good (j : ι) (hj : j ∈ others i) :
      gap (radial (y i-lat k)+rel x i j) < 1 := by
    by_contra! h
    have hb' : blocked (y i) (y j-y i) := by rw [hev]; exact ⟨k,hk,h⟩
    have hsc : score (y i) (y j-y i) = 12 := by
      unfold score
      rw [if_pos (hrow j),if_neg hnear,if_pos ⟨hr,hb'⟩]
    have hs := single_le_sum (f := fun j => score (y i) (y j-y i))
      (fun _ _ => (score_range _ _).1) hj
    dsimp only at hs
    rw [hsc] at hs
    have hh : ((Fintype.card ι - 1 : ℕ):ℝ) ≤ 12 := by
      exact_mod_cast (show Fintype.card ι - 1 ≤ 12 by omega)
    linarith
  have hs : radial (y i-lat k) ∈ stable (rel x i) i := by
    by_contra h
    apply hn i
    refine ⟨k,Or.inr ⟨?_,?_,fun j => good j.val j.property,h⟩⟩
    · exact hk ▸ hr
    · exact hk ▸ hu
  refine Or.inr ⟨i,k,hr,hu,hmax',hk,fun j hj => ?_⟩
  change gap (target y i k + (y j-y i)) < rho
  rw [hev j]
  exact (hs j hj).along le_rfl rho_lt.le

end Inaba13.Repair
