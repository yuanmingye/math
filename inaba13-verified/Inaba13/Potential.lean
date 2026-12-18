import Inaba13.Exposure

/-!
The local signed majorant. Positive contributions count exposed directions,
and a negative contribution can arise only when i is the unique farthest point. At
most one lattice translate can have a negative contribution.
-/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory Short Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι)

def prize (z : ℂ) : ℝ :=
  (exposed v i).indicator 1 z - factor * (winner v i).indicator 1 z

structure Bound (g : ℂ → ℝ) : Prop where
  int : Integrable g
  budget : (∫ z, g z) ≤ 12*0.000075
  neg (z : ℂ) : g z < 0 → ‖z‖ < 1 ∧ z ∈ winner v i ∧ -factor ≤ g z
  pos (z : ℂ) : 1 ≤ ‖z‖ → ‖z‖ < 1.027 →
    (∀ j ∈ others i, gap (radial z+v j) < 1) → 1 ≤ g z

theorem majorant (hm : Fintype.card ι ≤ 13) : ∃ g, Bound v i g := by
  choose h hd hn hh using fun j => danger (v j)
  let m (z : ℂ) := ∑ j ∈ others i, h j z
  have h₁ : Integrable m := integrable_finset_sum _ fun j _ => (hd j).1
  have h₂ (z : ℂ) : 0 ≤ m z := sum_nonneg fun j _ => hn j z
  obtain ⟨ht,hb⟩ := transfer_mass (stable_meas v i)
  refine ⟨fun z => transfer (stable v i) z + m z, ht.add h₁, ?_, ?_, ?_⟩
  · rw [integral_add ht h₁]
    unfold m
    rw [integral_finset_sum (others i) (fun j _ => (hd j).1)]
    refine le_trans (add_le_add le_rfl (sum_le_sum (s := others i)
      fun j _ => (hd j).2)) ?_
    rw [sum_const,nsmul_eq_mul,others_card]
    have hn' : ((Fintype.card ι - 1 : ℕ):ℝ) ≤ 12 := by
      exact_mod_cast (show Fintype.card ι - 1 ≤ 12 by omega)
    linarith
  · intro z hz
    have ht' : transfer (stable v i) z < 0 := by linarith [h₂ z]
    obtain ⟨_,_,hu,he⟩ := transfer_neg ht'
    exact ⟨hu,neg_winner v i ht',by linarith [h₂ z]⟩
  · intro z hl hu hv
    by_cases he : radial z ∈ stable v i
    · exact (transfer_one hl hu he).symm.le.trans (le_add_of_nonneg_right (h₂ z))
    · change ¬∀ j ∈ others i, Stays (v j) (radial z) at he
      push_neg at he
      obtain ⟨j,hj,hj'⟩ := he
      have h₃ : h j z ≤ m z :=
        single_le_sum (f := fun j => h j z) (fun j _ => hn j z) hj
      exact ((hh j z hl hu (hv j hj) hj').trans h₃).trans
        (le_add_of_nonneg_left (transfer_nn _ hl))

variable {v i} {g : ℂ → ℝ}

lemma Bound.lower (h : Bound v i g) (z : ℂ) :
    -factor * (winner v i).indicator 1 z ≤ ∑ k ∈ corners, g (z-lat k) := by
  by_cases he : ∃ k ∈ corners, g (z-lat k) < 0
  · obtain ⟨k,hk,hg⟩ := he
    obtain ⟨hu,hs,hb⟩ := h.neg _ hg
    have hs' : z ∈ winner v i := by
      have hh := (winner_add v i (z-lat k) k).mpr hs
      rwa [sub_add_cancel] at hh
    rw [Set.indicator_of_mem hs',Pi.one_apply,mul_one]
    apply hb.trans
    rw [← add_sum_erase corners (fun l => g (z-lat l)) hk]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro l hl
    have hl' := (mem_erase.mp hl).1
    by_contra! hh
    have h' := (h.neg _ hh).1
    have hd := lat_separated hl'
    rw [dist_eq_norm] at hd
    have ht := norm_sub_le (z-lat k) (z-lat l)
    rw [sub_sub_sub_cancel_left] at ht
    linarith
  · push_neg at he
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr factor_pos.le)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (sum_nonneg he)

theorem Bound.dominates (h : Bound v i g) {a b : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    prize v i (chart a b) ≤ ∑ k ∈ corners, g (chart a b-lat k) := by
  let z := chart a b
  change prize v i z ≤ ∑ k ∈ corners, g (z-lat k)
  unfold prize
  by_cases he : z ∈ exposed v i
  · rw [Set.indicator_of_mem he, Pi.one_apply]
    refine le_trans (sub_le_self _ (mul_nonneg factor_pos.le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _))) ?_
    obtain ⟨hl,hu,k,hk,hv⟩ := he
    have hm : k ∈ corners := corner_mem ha hb (by change ‖z-lat k‖ < 1.5; linarith)
    apply (h.pos (z-lat k) (by linarith) (by linarith) hv).trans
    refine single_le_sum (f := fun l => g (z-lat l)) ?_ hm
    intro l _
    exact le_of_not_gt fun hd => (not_lt.mpr (hl.trans (gap_le z l))) (h.neg _ hd).1
  · rw [Set.indicator_of_notMem he,zero_sub,← neg_mul]
    exact h.lower z

end Inaba13.Joint
