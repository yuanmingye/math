import Inaba13.RadialTransfer

/-!
Fix a configuration of displacements v, measured from one of the points i.
The projected boundary point is strictly covered for each of the other
points in an exposed direction. A stable direction also works throughout
the inner shell, using one and the same disk for each of those points.
-/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory Short Finset
open scoped Classical
set_option maxHeartbeats 1200000

lemma Stays.along {v e : ℂ} (h : Stays v e) {r : ℝ} (hl : rho ≤ r) (hu : r ≤ 1) :
    gap ((r:ℂ)*e+v) < r := by
  obtain ⟨k,ha,hb⟩ := h
  apply lt_of_le_of_lt (gap_le _ k)
  let a := (r-rho)/(1-rho)
  let b := (1-r)/(1-rho)
  have hd : 0 < 1-rho := sub_pos.mpr rho_lt
  have h₁ : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) hd.le
  have h₂ : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu) hd.le
  have h₃ : a+b=1 := by unfold a b; field_simp; ring
  have h₄ : a+b*rho=r := by unfold a b; field_simp; ring
  have he : (r:ℂ)*e+v-lat k =
      (a:ℂ)*(e+v-lat k)+(b:ℂ)*((rho:ℂ)*e+v-lat k) := by
    have h₅ : (a:ℂ)+b=1 := by exact_mod_cast h₃
    have h₆ : (a:ℂ)+b*rho=r := by exact_mod_cast h₄
    linear_combination (lat k-v)*h₅ - e*h₆
  rw [he]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg h₁,Real.norm_of_nonneg h₂]
  rcases h₁.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add,show b=1 by linarith,one_mul]
    rw [← h,show b=1 by linarith,zero_add,one_mul] at h₄
    exact hb.trans_eq h₄
  · nlinarith [mul_lt_mul_of_pos_left ha h,mul_le_mul_of_nonneg_left hb.le h₂]

variable {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι)

def success : Set ℂ := {z | ∀ j, gap (z+v j) < 1}
def stable : Set ℂ := {e | ∀ j ∈ others i, Stays (v j) e}

def exposed : Set ℂ := {z | 1 ≤ gap z ∧ gap z < 1.027 ∧
    ∃ k, gap z = ‖z-lat k‖ ∧ ∀ j ∈ others i, gap (radial (z-lat k)+v j) < 1}

lemma success_meas : MeasurableSet (success v) := by
  unfold success
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_lt (gap_cont.measurable.comp (measurable_id.add measurable_const)) measurable_const

lemma stable_meas : MeasurableSet (stable v i) := by
  unfold stable
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro _
  unfold Stays
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro k
  exact (measurableSet_lt ((measurable_id.add measurable_const).sub
    measurable_const).norm measurable_const).inter (measurableSet_lt
      (((measurable_const.mul measurable_id).add measurable_const).sub
        measurable_const).norm measurable_const)

lemma exposed_meas : MeasurableSet (exposed v i) := by
  unfold exposed
  refine (measurableSet_le measurable_const gap_cont.measurable).inter
    ((measurableSet_lt gap_cont.measurable measurable_const).inter ?_)
  change MeasurableSet {z | ∃ k, gap z = ‖z-lat k‖ ∧
    ∀ j ∈ others i, gap (radial (z-lat k)+v j) < 1}
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro k
  refine (measurableSet_eq_fun gap_cont.measurable
    (measurable_id.sub measurable_const).norm).inter ?_
  change MeasurableSet {z | ∀ j ∈ others i, gap (radial (z-lat k)+v j) < 1}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_lt (gap_cont.measurable.comp
      ((radial_meas.comp (measurable_id.sub measurable_const)).add measurable_const)) measurable_const

omit [Fintype ι] in
lemma success_add (z : ℂ) (k : ℤ × ℤ) : z+lat k ∈ success v ↔ z ∈ success v := by
  simp only [success,Set.mem_setOf_eq,add_right_comm z (lat k),gap_add]

lemma exposed_add (z : ℂ) (k : ℤ × ℤ) : z+lat k ∈ exposed v i ↔ z ∈ exposed v i := by
  simp only [exposed,Set.mem_setOf_eq,gap_add]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨l,he⟩
    use l-k
    rwa [show z - lat (l-k) = z+lat k-lat l by rw [lat_sub]; ring]
  · rintro ⟨l,he⟩
    use l+k
    rwa [lat_add,add_sub_add_right_eq_sub]

def winner : Set ℂ :=
  {z | gap z < 1 ∧ ∀ j ∈ others i, gap (z+v j) < gap z}

lemma winner_meas : MeasurableSet (winner v i) := by
  unfold winner
  refine (measurableSet_lt gap_cont.measurable measurable_const).inter ?_
  change MeasurableSet {z | ∀ j ∈ others i, gap (z+v j) < gap z}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_lt (gap_cont.measurable.comp (measurable_id.add measurable_const))
      gap_cont.measurable

lemma winner_add (z : ℂ) (k : ℤ × ℤ) : z+lat k ∈ winner v i ↔ z ∈ winner v i := by
  simp only [winner,Set.mem_setOf_eq,add_right_comm z (lat k),gap_add]

lemma inside {z : ℂ} (h : ‖z‖ < 1) : gap z = ‖z‖ := by
  obtain ⟨k,hk⟩ := nearest z
  by_cases he : k = 0
  · simpa [he] using hk
  have hd := lat_separated he
  rw [dist_eq_norm,lat_zero,sub_zero] at hd
  have hu := gap_le z 0
  rw [lat_zero,sub_zero] at hu
  have ht := norm_sub_le z (z-lat k)
  rw [sub_sub_cancel] at ht
  linarith

lemma neg_winner {z : ℂ} (h : transfer (stable v i) z < 0) :
    z ∈ winner v i := by
  obtain ⟨he,hl,hu,_⟩ := transfer_neg h
  refine ⟨(inside hu).trans_lt hu,?_⟩
  intro j hj
  have hh := (he j hj).along hl hu.le
  rw [radial_mul (rho_pos.trans_le hl),← inside hu] at hh
  exact hh

end Inaba13.Joint
