import Inaba13.ArcBox
import Inaba13.Rounding
import Mathlib.Algebra.Order.Round

/-! For every displacement at most four lattice centres can interfere.
Two distinct ones in the same parity class would be four units apart. -/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory Short Finset
open scoped Classical
set_option maxHeartbeats 1000000

def parity (k : ℤ × ℤ) := (k.1 % 2,k.2 % 2)

lemma parity_mem (k : ℤ × ℤ) : parity k ∈ corners := by
  simp only [parity,corners,mem_product,mem_insert,mem_singleton]
  omega

lemma unique {v : ℂ} {k l : ℤ × ℤ} (hk : ‖lat k-v‖ < 2) (hl : ‖lat l-v‖ < 2)
    (hp : parity k = parity l) : k = l := by
  by_contra h
  let a := ((k.1-l.1)/2,(k.2-l.2)/2)
  have he : k-l = a+a := by
    simp only [parity, Prod.mk.injEq] at hp
    apply Prod.ext <;> simp only [a,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] <;> omega
  have ha : a ≠ 0 := by
    intro hh
    apply h
    apply sub_eq_zero.mp
    simpa [hh] using he
  have hd := lat_separated ha
  rw [dist_eq_norm,lat_zero,sub_zero] at hd
  have ht := norm_sub_le (lat k-v) (lat l-v)
  rw [sub_sub_sub_cancel_right,← lat_sub,he,lat_add,← two_mul,norm_mul,
    show ‖(2:ℂ)‖ = 2 by norm_num] at ht
  linarith

lemma four (v : ℂ) : ∃ c : ℤ × ℤ → ℤ × ℤ, ∀ k, ‖lat k-v‖ < 2 → c (parity k) = k := by
  have pick (d : ℤ × ℤ) : ∃ c, ∀ k, ‖lat k-v‖ < 2 → parity k = d → c = k := by
    by_cases he : ∃ l, ‖lat l-v‖ < 2 ∧ parity l = d
    · obtain ⟨l,hl,h⟩ := he
      exact ⟨l,fun k hk hp => unique hl hk (h.trans hp.symm)⟩
    · exact ⟨0,fun k hk hp => (he ⟨k,hk,hp⟩).elim⟩
  choose c hc using pick
  exact ⟨c, fun k hk => hc _ _ hk rfl⟩

def Stays (v e : ℂ) : Prop :=
  ∃ k, ‖e + v - lat k‖ < 1 ∧ ‖(rho:ℂ)*e + v - lat k‖ < rho

lemma nearby (v : ℂ) : ∃ k, ‖lat k - v‖ ≤ 1.75 := by
  obtain ⟨x,y,rfl⟩ := chart_surj v
  let k := (round x,round y)
  have ht : chart x y - lat k = chart (x-k.1) (y-k.2) := by
    rw [sub_eq_iff_eq_add,lat,← chart_add,sub_add_cancel,sub_add_cancel]
  refine ⟨k,?_⟩
  rw [norm_sub_rev,ht]
  exact (grid_error (abs_sub_round x) (abs_sub_round y)).trans (by norm_num)

theorem danger (v : ℂ) : ∃ g : ℂ → ℝ, (Integrable g ∧ (∫ z, g z) ≤ 0.000075) ∧ (∀ z, 0 ≤ g z) ∧
    ∀ z, 1 ≤ ‖z‖ → ‖z‖ < 1.027 → gap (radial z+v) < 1 → ¬Stays v (radial z) → 1 ≤ g z := by
  obtain ⟨c,hc⟩ := four v
  choose g hg hn hp using fun d => guard (lat (c d) - v)
  refine ⟨fun z => ∑ d ∈ corners, g d z, ⟨integrable_finset_sum _ (fun d _ => (hg d).1),?_⟩,
    fun z => sum_nonneg fun d _ => hn d z,?_⟩
  · rw [integral_finset_sum corners (fun d _ => (hg d).1)]
    simp_rw [fun d => (hg d).2]
    obtain ⟨k,hk⟩ := nearby v
    have hpk := parity_mem k
    have hcard : (corners.erase (parity k)).card = 3 := by
      rw [card_erase_of_mem hpk]
      norm_num [corners]
    rw [← add_sum_erase _ _ hpk, hc _ (by linarith : ‖lat k-v‖ < 2)]
    have hsmall : span (lat k-v) = 0.0000005 := if_pos hk
    rw [hsmall]
    have hrest := sum_le_sum (s := corners.erase (parity k)) fun d _ =>
      mul_le_mul_of_nonneg_left (span_le (lat (c d)-v))
        (by norm_num : (0:ℝ) ≤ 2*0.0271*1.027)
    rw [sum_const,hcard,nsmul_eq_mul] at hrest
    linarith
  · intro z hl hu ha h
    obtain ⟨k,hk⟩ := nearest (radial z+v)
    rw [hk] at ha
    have hb : rho ≤ ‖(rho:ℂ)*radial z+v-lat k‖ := le_of_not_gt (fun h' => h ⟨k,ha,h'⟩)
    have hr := radial_unit (z := z) (by linarith)
    have hc' : ‖lat k-v‖ < 2 := by
      have ht := norm_sub_le (radial z) (radial z+v-lat k)
      rw [show radial z-(radial z+v-lat k) = lat k-v by ring] at ht
      linarith
    refine le_trans ?_ (single_le_sum (f := fun d => g d z) (fun d _ => hn d z) (parity_mem k))
    apply hp _ z hl hu
    rw [hc _ hc']
    refine ⟨hr,?_,?_⟩
    · rwa [show radial z-(lat k-v) = radial z+v-lat k by ring]
    · rwa [show (rho:ℂ)*radial z-(lat k-v) = (rho:ℂ)*radial z+v-lat k by ring]

end Inaba13.Joint
