import Inaba13.Joint

/-! Repetitions need no probability penalty. A configuration with at most
one distinct point can be included in a pair at distance one. -/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory Finset
open scoped Classical

lemma enlarge (s : Finset ℂ) (hd : Small s) (hn : s.card ≤ 13) :
    ∃ t : Finset ℂ, s ⊆ t ∧ Small t ∧ 2 ≤ t.card ∧ t.card ≤ 13 := by
  by_cases he : 2 ≤ s.card
  · exact ⟨s,Subset.rfl,hd,he,hn⟩
  have hh : ∃ z : ℂ, ∀ x ∈ s, x = z := by
    by_cases hs : s.Nonempty
    · obtain ⟨z,hz⟩ := hs
      exact ⟨z,fun x hx => card_le_one.mp (by omega : s.card ≤ 1) x hx z hz⟩
    · exact ⟨0,fun x hx => (hs ⟨x,hx⟩).elim⟩
  obtain ⟨z,hz⟩ := hh
  have hne : z ≠ z+1 := by simp
  have hcard : ({z,z+1} : Finset ℂ).card = 2 := by simp [hne]
  refine ⟨{z,z+1},fun x hx => by simp [hz x hx],?_,hcard.ge,hcard.le.trans (by decide)⟩
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [dist_eq_norm]

theorem arbitrary (est : Wide.Estimate) {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (hd : ∀ i j, dist (p i) (p j) ≤ 48) (hn : Fintype.card ι ≤ 13) :
    0.00634 < uniform.real (goodAngles p) ∧
    0.0000000108 < sample.real (goodTrials p) := by
  let s := univ.image p
  have hs : Small s := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hd i j
  obtain ⟨t,ht,hs',ha,hb⟩ := enlarge s hs (card_image_le.trans (by simpa using hn))
  let q : t → ℂ := fun i => i.val
  have ha' : 2 ≤ Fintype.card t := by rwa [Fintype.card_coe]
  have hb' : Fintype.card t ≤ 13 := by rwa [Fintype.card_coe]
  have hq : ∀ i j, dist (q i) (q j) ≤ 48 := fun i j => hs' _ i.property _ j.property
  have hp (i : ι) : p i ∈ t := ht (mem_image_of_mem p (mem_univ i))
  constructor
  · apply lt_of_lt_of_le (Deep.angles est q Subtype.val_injective hq ha' hb')
    refine measureReal_mono ?_
    rintro u ⟨b,h⟩
    exact ⟨b,fun i => h ⟨p i,hp i⟩⟩
  · apply lt_of_lt_of_le (quantitative q est Subtype.val_injective hq ha' hb')
    exact measureReal_mono fun _ h i => h ⟨p i,hp i⟩

end Inaba13.Joint
