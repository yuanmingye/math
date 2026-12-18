import Inaba13.LocalChance

/-!
A single correction of the sampled translation.  Charge only the thin
inner rim and the exceptional *unstable* projected directions.  Unlike
the bound for an unmodified random sample, this step needs no ratio of
outer to inner annulus areas.
-/
noncomputable section
namespace Inaba13.Repair
open MeasureTheory Short Joint Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι)

def exceptional : Set ℂ := {z |
  (rho ≤ ‖z‖ ∧ ‖z‖ < 1) ∨
  (1 ≤ ‖z‖ ∧ ‖z‖ < 1.027 ∧ radial z ∈ success (fun j : {j // j ∈ others i} => v j.val) ∧
    radial z ∉ stable v i)}

def trouble : Set ℂ := {z | ∃ k, z - lat k ∈ exceptional v i}

lemma trouble_meas : MeasurableSet (trouble v i) := by
  have h : MeasurableSet (exceptional v i) :=
    ((measurableSet_le measurable_const measurable_id.norm).inter
      (measurableSet_lt measurable_id.norm measurable_const)).union
      ((measurableSet_le measurable_const measurable_id.norm).inter
        ((measurableSet_lt measurable_id.norm measurable_const).inter
          ((radial_meas (success_meas (fun j : {j // j ∈ others i} => v j.val))).inter
            (radial_meas (stable_meas v i)).compl)))
  unfold trouble
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun _ => (measurable_id.sub measurable_const) h

lemma trouble_add (z : ℂ) (k : ℤ × ℤ) : z+lat k ∈ trouble v i ↔ z ∈ trouble v i := by
  constructor
  · rintro ⟨l,he⟩
    use l-k
    rwa [show z - lat (l-k) = z+lat k-lat l by rw [lat_sub]; ring]
  · rintro ⟨l,he⟩
    use l+k
    rwa [lat_add,add_sub_add_right_eq_sub]

def ring (z : ℂ) := light Set.univ 1 z - light Set.univ rho z

lemma ring_eq (z : ℂ) : ring z = if rho ≤ ‖z‖ ∧ ‖z‖ < 1 then 1 else 0 := by
  simp only [ring,light,Set.indicator_apply,Set.mem_setOf_eq,Set.mem_univ,and_true,Pi.one_apply]
  by_cases hr : ‖z‖ < rho
  · simp [hr,hr.trans rho_lt,not_le.mpr hr]
  · by_cases ht : ‖z‖ < 1 <;> simp [hr,ht,le_of_not_gt hr]

lemma ring_size : Integrable ring ∧ (∫ z, ring z) ≤ 0.0000008 := by
  have ha := light_int (R := Set.univ) MeasurableSet.univ 1
  have hb := light_int (R := Set.univ) MeasurableSet.univ rho
  refine ⟨ha.sub hb,?_⟩
  unfold ring
  rw [integral_sub ha hb,light_area Set.univ rho_pos,Disks.unit_area]
  unfold rho
  linarith only [Real.pi_lt_d20]

lemma envelope (hm : Fintype.card ι ≤ 13) :
    ∃ g : ℂ → ℝ, Integrable g ∧ (∫ z, g z) ≤ 0.0009008 ∧ (∀ z, 0 ≤ g z) ∧
    ∀ z ∈ exceptional v i, 1 ≤ g z := by
  choose h hd hn hh using fun j => danger (v j)
  let m (z : ℂ) := ∑ j ∈ others i, h j z
  have h₁ : Integrable m := integrable_finset_sum _ fun j _ => (hd j).1
  have h₂ (z : ℂ) : 0 ≤ m z := sum_nonneg fun j _ => hn j z
  have h₃ (z : ℂ) : 0 ≤ ring z := by rw [ring_eq]; split <;> norm_num
  refine ⟨fun z => ring z + m z, ring_size.1.add h₁, ?_, fun z => add_nonneg (h₃ z) (h₂ z), ?_⟩
  · rw [integral_add ring_size.1 h₁]
    unfold m
    rw [integral_finset_sum (others i) (fun j _ => (hd j).1)]
    refine le_trans (add_le_add ring_size.2 (sum_le_sum (s := others i)
      fun j _ => (hd j).2)) ?_
    rw [sum_const,nsmul_eq_mul,others_card]
    have hn' : ((Fintype.card ι - 1 : ℕ):ℝ) ≤ 12 := by
      exact_mod_cast (show Fintype.card ι - 1 ≤ 12 by omega)
    linarith
  · rintro z (hr|⟨hl,hu,hv,he⟩)
    · change 1 ≤ ring z + m z
      rw [ring_eq,if_pos hr]
      exact le_add_of_nonneg_right (h₂ z)
    · change ¬∀ j ∈ others i, Stays (v j) (radial z) at he
      push_neg at he
      obtain ⟨j,hj,hj'⟩ := he
      have hs : h j z ≤ m z :=
        single_le_sum (f := fun j => h j z) (fun j _ => hn j z) hj
      exact ((hh j z hl hu (hv ⟨j,hj⟩) hj').trans hs).trans
        (le_add_of_nonneg_left (h₃ z))

def loss := (trouble v i).indicator (1 : ℂ → ℝ)

lemma loss_int (c : ℂ) :
    Integrable (fun p : ℝ × ℝ => loss v i (c+chart p.1 p.2)) square :=
  (integrable_const (μ := square) (1:ℝ)).indicator
    ((measurable_const.add chart_cont.measurable) (trouble_meas v i))

theorem loss_bound (c : ℂ) (hm : Fintype.card ι ≤ 13) :
    (∫ p : ℝ × ℝ, loss v i (c+chart p.1 p.2) ∂square) ≤ 0.0002602 := by
  have hj : Integrable (fun p : ℝ × ℝ => loss v i (chart p.1 p.2)) square := by
    simpa using loss_int v i 0
  have hF (z k) : loss v i (z+lat k) = loss v i z := by
    simp only [loss,Set.indicator_apply,Pi.one_apply,trouble_add]
  rw [periodic_mean (loss v i) hF c (loss_int v i c) hj]
  obtain ⟨g,hi,hb,hn,hg⟩ := envelope v i hm
  obtain ⟨ha,hh⟩ := periodize_upper hi (fun z hz => (not_lt.mpr (hn z) hz).elim)
  refine le_trans (integral_mono_ae hj hh ?_) (ha.trans ?_)
  · have hbox : ∀ᵐ p : ℝ × ℝ ∂square, p ∈ cube := by
      unfold square uniform cube
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hbox] with p hp
    let z := chart p.1 p.2
    change loss v i z ≤ ∑ k ∈ corners, g (z-lat k)
    unfold loss
    by_cases he : z ∈ trouble v i
    · rw [Set.indicator_of_mem he,Pi.one_apply]
      obtain ⟨k,hk⟩ := he
      have hu : ‖z-lat k‖ < 1.5 := by
        rcases hk with h|h
        · linarith [h.2]
        · linarith [h.2.1]
      have hc : k ∈ corners := corner_mem hp.1 hp.2 hu
      exact (hg _ hk).trans (single_le_sum (f := fun k => g (z-lat k)) (fun _ _ => hn _) hc)
    · rw [Set.indicator_of_notMem he]
      exact sum_nonneg fun _ _ => hn _
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt 3)).mpr
    have hs : 1.731 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [hb,hs]

end Inaba13.Repair
