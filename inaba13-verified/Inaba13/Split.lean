import Inaba13.Lattice
import Mathlib.Data.Finset.Max

/-! Removing the diameter restriction without pretending a single lattice
works across all components. Unused disks are discarded before gluing. -/
noncomputable section
namespace Inaba13
open Finset
open scoped Classical

def Apart (s t : Finset ℂ) := ∀ x ∈ s, ∀ y ∈ t, 4 ≤ dist x y

lemma glue {s t : Finset ℂ} (hs : Covered s) (ht : Covered t) (hst : Apart s t) :
    Covered (s ∪ t) := by
  obtain ⟨a,ha,hac⟩ := hs
  obtain ⟨b,hb,hbc⟩ := ht
  let A := a.filter (fun c => ∃ x ∈ s, dist x c < 1)
  let B := b.filter (fun c => ∃ y ∈ t, dist y c < 1)
  have hcross : ∀ c ∈ A, ∀ d ∈ B, 2 ≤ dist c d := by
    intro c hc d hd
    obtain ⟨_,x,hx,hxc⟩ := mem_filter.mp hc
    obtain ⟨_,y,hy,hyd⟩ := mem_filter.mp hd
    rw [dist_comm] at hyd
    linarith [hst x hx y hy, dist_triangle4 x c d y]
  refine ⟨A ∪ B, ?_, ?_⟩
  · intro c hc d hd hne
    rcases mem_union.mp hc with hc|hc <;> rcases mem_union.mp hd with hd|hd
    · exact ha _ (mem_filter.mp hc).1 _ (mem_filter.mp hd).1 hne
    · exact hcross _ hc _ hd
    · rw [dist_comm]; exact hcross _ hd _ hc
    · exact hb _ (mem_filter.mp hc).1 _ (mem_filter.mp hd).1 hne
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨c,hc,hxc⟩ := hac x hx
      exact ⟨c, mem_union_left _ (mem_filter.mpr ⟨hc,x,hx,hxc⟩),hxc⟩
    · obtain ⟨d,hd,hxd⟩ := hbc x hx
      exact ⟨d, mem_union_right _ (mem_filter.mpr ⟨hd,x,hx,hxd⟩),hxd⟩

def Small (s : Finset ℂ) := ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 48

/-- Grow a connected subset one point at a time. Each step moves at most 4. -/
lemma small_of_no_cut (s : Finset ℂ) (hn : s.card ≤ 13)
    (h : ∀ t : Finset ℂ, t ⊂ s → t.Nonempty → ¬ Apart t (s \ t)) : Small s := by
  intro x hx y hy
  have grow : ∀ k : ℕ, k < s.card →
      ∃ t : Finset ℂ, t ⊆ s ∧ t.card = k+1 ∧ ∀ z ∈ t, dist x z ≤ 4*(k:ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨{x}, singleton_subset_iff.mpr hx, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨t,ht,htc,hbound⟩ := ih (by omega)
      have hstrict := (ssubset_iff_of_subset ht).mpr
        (exists_mem_notMem_of_card_lt_card (by omega))
      have hne : t.Nonempty := card_pos.mp (by omega)
      have step := h t hstrict hne
      unfold Apart at step
      push_neg at step
      obtain ⟨u,hu,v,hv,hclose⟩ := step
      obtain ⟨hvs,hvt⟩ := mem_sdiff.mp hv
      refine ⟨insert v t, insert_subset hvs ht, by rw [card_insert_of_notMem hvt, htc], ?_⟩
      intro z hz
      push_cast
      rcases mem_insert.mp hz with rfl|hz
      · linarith [dist_triangle x u z, hbound u hu]
      · linarith [hbound z hz]
  have hpos := card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  obtain ⟨t,ht,htc,hbound⟩ := grow (s.card-1) (by omega)
  have he : t = s := eq_of_subset_of_card_le ht (by omega)
  subst t
  have hu : ((s.card-1:ℕ):ℝ) ≤ 12 := by exact_mod_cast (show s.card-1 ≤ 12 by omega)
  linarith [hbound y hy]

theorem global_of_local
    (localResult : ∀ s : Finset ℂ, 2 ≤ s.card → s.card ≤ 13 → Small s → Fits s)
    (s : Finset ℂ) (hn : s.card ≤ 13) : Covered s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h1 : s.card ≤ 1
    · exact ⟨s, fun a ha b hb hne => (hne (card_le_one.mp h1 a ha b hb)).elim,
        fun x hx => ⟨x,hx,by simp⟩⟩
    by_cases hcut : ∃ t : Finset ℂ, t ⊂ s ∧ t.Nonempty ∧ Apart t (s \ t)
    · obtain ⟨t,ht,htne,hsep⟩ := hcut
      have hu := sdiff_ssubset ht.1 htne
      have hcov := glue (ih t ht ((card_le_card ht.1).trans hn))
        (ih _ hu ((card_le_card hu.1).trans hn)) hsep
      rwa [union_sdiff_of_subset ht.1] at hcov
    · push_neg at hcut
      exact fits_covered (localResult s (by omega) hn (small_of_no_cut s hn hcut))

end Inaba13
