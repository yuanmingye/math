import Inaba13.Split

/-! A finite partition, chosen before any random sample. A nonempty
input has only nonempty blocks. The empty input uses one empty block. -/
noncomputable section
namespace Inaba13.Groups
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

structure Plan (s : Finset ℂ) (B : Finset (Finset ℂ)) : Prop where
  exists_block : B.Nonempty
  covers : ∀ x, x ∈ s ↔ ∃ b ∈ B, x ∈ b
  used : ∀ b ∈ B, s.Nonempty → b.Nonempty
  small : ∀ b ∈ B, Small b
  apart : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Apart b c

variable {s t : Finset ℂ} {B C : Finset (Finset ℂ)}

lemma Plan.within (h : Plan s B) {b} (hb : b ∈ B) : b ⊆ s :=
  fun x hx => (h.covers x).mpr ⟨b,hb,hx⟩

lemma single (hs : Small s) : Plan s {s} := by
  exact ⟨singleton_nonempty _,by simp,by simp,by simpa using hs,by simp⟩

lemma combine (h : Plan s B) (k : Plan t C) (hs : s.Nonempty)
    (ht : t.Nonempty) (hd : Apart s t) : Plan (s ∪ t) (B ∪ C) := by
  refine ⟨h.exists_block.mono subset_union_left,?_,?_,?_,?_⟩
  · intro x
    rw [mem_union,h.covers,k.covers]
    constructor
    · rintro (⟨b,hb,hx⟩|⟨c,hc,hx⟩)
      · exact ⟨b,mem_union_left _ hb,hx⟩
      · exact ⟨c,mem_union_right _ hc,hx⟩
    · rintro ⟨b,hb,hx⟩
      rcases mem_union.mp hb with hu|hu
      · exact Or.inl ⟨b,hu,hx⟩
      · exact Or.inr ⟨b,hu,hx⟩
  · intro b hb _
    exact (mem_union.mp hb).elim (fun hh => h.used b hh hs) (fun hh => k.used b hh ht)
  · intro b hb
    exact (mem_union.mp hb).elim (h.small b) (k.small b)
  · intro b hb c hc hne
    rcases mem_union.mp hb with hb|hb <;> rcases mem_union.mp hc with hc|hc
    · exact h.apart b hb c hc hne
    · exact fun x hx y hy => hd _ (h.within hb hx) _ (k.within hc hy)
    · intro x hx y hy
      rw [dist_comm]
      exact hd _ (h.within hc hy) _ (k.within hb hx)
    · exact k.apart b hb c hc hne

theorem decompose (s : Finset ℂ) (hn : s.card ≤ 13) : ∃ B, Plan s B := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hcut : ∃ t : Finset ℂ, t ⊂ s ∧ t.Nonempty ∧ Apart t (s \ t)
    · obtain ⟨t,ht,hne,hd⟩ := hcut
      have hu := sdiff_ssubset ht.1 hne
      obtain ⟨B,hB⟩ := ih t ht ((card_le_card ht.1).trans hn)
      obtain ⟨C,hC⟩ := ih _ hu ((card_le_card hu.1).trans hn)
      have he : (s \ t).Nonempty := sdiff_nonempty.mpr ht.2
      have hg := combine hB hC hne he hd
      rw [union_sdiff_of_subset ht.1] at hg
      exact ⟨_,hg⟩
    · push_neg at hcut
      exact ⟨_,single (small_of_no_cut s hn hcut)⟩

theorem Plan.count (h : Plan s B) : (∑ i : B, i.val.card) = s.card := by
  have hh : B.biUnion id = s := by
    ext x
    rw [mem_biUnion,h.covers]
    rfl
  have hp : (B : Set (Finset ℂ)).PairwiseDisjoint id := by
    intro b hb c hc hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have ht := h.apart b hb c hc hne x hx x hx'
    rw [dist_self] at ht
    linarith
  rw [sum_coe_sort B Finset.card]
  exact (card_biUnion hp).symm.trans (congrArg Finset.card hh)

lemma Plan.main (h : Plan s B) (hn : s.card ≤ 13) :
    ∃ i : B, i.val.card ≤ 13 ∧ (∀ j ∈ univ.erase i, j.val.card ≤ 10) ∧
      (∑ j ∈ univ.erase i, j.val.card) ≤ 13-i.val.card := by
  obtain ⟨b,hb,hm⟩ := exists_max_image B Finset.card h.exists_block
  let i : B := ⟨b,hb⟩
  have hh := h.count
  rw [← sum_erase_add _ _ (mem_univ i)] at hh
  refine ⟨i,by omega,?_,by omega⟩
  intro j hj
  have hu : j.val.card ≤ i.val.card := hm j.val j.property
  have ht := single_le_sum (f := fun j : B => j.val.card) (fun _ _ => Nat.zero_le _) hj
  dsimp only at ht
  omega

end Inaba13.Groups
