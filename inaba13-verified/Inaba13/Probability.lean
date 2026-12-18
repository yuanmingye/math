import Inaba13.Certificate

/-! Positive probability of success when both rotation and translation
are sampled. This is distinct from the quantitative orientation result. -/
noncomputable section
namespace Inaba13
open MeasureTheory

variable {ι : Type*} [Fintype ι]

def goodTrials (p : ι → ℂ) : Set Ω := {u | ∀ i, gap (place u (p i)) < 1}

lemma trials_open (p : ι → ℂ) : IsOpen (goodTrials p) := by
  unfold goodTrials
  rw [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (gap_cont.comp (place_cont _)) continuous_const

private lemma reduce_shift (a b : ℝ) (x : ℂ) :
    gap (x+chart (Int.fract a) (Int.fract b)) = gap (x+chart a b) := by
  rw [← gap_add (x+chart _ _) (⌊a⌋,⌊b⌋),add_assoc]
  simp only [lat,← chart_add,Int.fract_add_floor]

theorem joint_positive_of_angles (p : ι → ℂ) (h : 0 < uniform.real (goodAngles p)) :
    0 < sample.real (goodTrials p) := by
  let A := Set.Ioo (0:ℝ) 1
  let C := A ×ˢ A ×ˢ A
  have ha : IsOpen A := isOpen_Ioo
  have hc : IsOpen C := ha.prod (ha.prod ha)
  have hne : (goodAngles p ∩ Set.Ioc (0:ℝ) 1).Nonempty := by
    unfold uniform at h
    rw [measureReal_restrict_apply (goodAngles_open p).measurableSet] at h
    by_contra! he
    simp [he] at h
  obtain ⟨t,⟨z,hz⟩,ht⟩ := hne
  obtain ⟨a,b,rfl⟩ := chart_surj z
  let u : Ω := (t,Int.fract a,Int.fract b)
  have hu : u ∈ goodTrials p := by
    intro i
    change gap (rot t * p i + chart (Int.fract a) (Int.fract b)) < 1
    rw [reduce_shift]
    exact hz i
  have hcl : u ∈ closure C := by
    unfold C A
    rw [closure_prod_eq,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨Set.Ioc_subset_Icc_self ht,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩
  have hne' := mem_closure_iff.mp hcl _ (trials_open p) hu
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  unfold sample uniform
  rw [Measure.prod_restrict,Measure.prod_restrict,
    Measure.restrict_apply (trials_open p).measurableSet]
  let μ := (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
  apply lt_of_lt_of_le (((trials_open p).inter hc).measure_pos μ hne')
  exact measure_mono (Set.inter_subset_inter (Set.Subset.refl _) (Set.prod_mono Set.Ioo_subset_Ioc_self
    (Set.prod_mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self)))

theorem probability_of_table (h : TableBounds) (p : ι → ℂ) (hp : Function.Injective p)
    (hd : ∀ i j, dist (p i) (p j) ≤ 48) (hn : 2 ≤ Fintype.card ι)
    (hm : Fintype.card ι ≤ 13) :
    0.006 < uniform.real (goodAngles p) ∧ 0 < sample.real (goodTrials p) := by
  have he := good_angles_of_pair_estimate (pair_of_annulus (annulus_of_table h)) p hp hd hn hm
  exact ⟨he,joint_positive_of_angles p (by linarith)⟩

end Inaba13
