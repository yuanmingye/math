import Inaba13.Many.Groups
import Inaba13

/-! Unconditional results using a simultaneous correction for many pairs.
The bound for an unmodified sample uses a single translation on a set
of diameter ≤48. For arbitrary diameter we give a separate experiment
using independent translations on blocks and one shared random angle. -/
noncomputable section
namespace Inaba13.Many
open Groups MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 1800000

theorem moment {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    (∫ u, Deep.cap p u ∂sample) < 0.99029101 * ((Fintype.card ι - 1 : ℕ):ℝ) ∧
      0.00970899 < sample.real (Deep.low p) :=
  ⟨mean p Fast.all_radii hp hd hn hm, low_probability Fast.all_radii p hp hd hn hm⟩

theorem probability {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (hd : ∀ i j, dist (p i) (p j) ≤ 48) (hn : Fintype.card ι ≤ 13) :
    0.00970899 < uniform.real (goodAngles p) ∧
    0.00000002309 < sample.real (goodTrials p) ∧
    0.00000001997 < sample.real (Margin.safeTrials p) := by
  obtain ⟨a,b⟩ := arbitrary Fast.all_radii p hd hn
  exact ⟨a,b,by linarith only [b,Margin.loss_total p hn]⟩

/-- A single translation for the entire set, followed by at most
one prescribed correction. No cardinality lower bound is required. -/
theorem one_group (s : Finset ℂ) (hd : Small s) (hs : s.card ≤ 13) :
    0.00632639 < sample.real (Repair.attempt s) := by
  by_cases h : 2 ≤ s.card
  · let p := fun i : s => i.val
    have hn : 2 ≤ Fintype.card s := by rwa [Fintype.card_coe]
    have hm : Fintype.card s ≤ 13 := by rwa [Fintype.card_coe]
    have hp : ∀ i j, dist (p i) (p j) ≤ 48 := fun i j => hd _ i.property _ j.property
    have he := (moment p Subtype.val_injective hp hn hm).1
    have hh := Repair.average p hm
    have ht : (0:ℝ) < ((Fintype.card s - 1 : ℕ):ℝ) := by
      exact_mod_cast (show 0 < Fintype.card s - 1 by omega)
    change 0.00632639 < sample.real (Repair.accepted p)
    by_contra! hu
    nlinarith only [hu,he,hh,ht]
  obtain ⟨hi,he⟩ := Test.mean_chance Repair.attempt Repair.attempt_meas s
  have hm := integral_mono (integrable_const _) hi (fun t => Repair.ten s t (by omega))
  rw [integral_const,he] at hm
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hm
  refine lt_of_lt_of_le ?_ hm
  exact lt_of_lt_of_le (by norm_num : (0.00632639:ℝ) < 0.75^1)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- If every point has a neighbour at distance <4, all five estimates
apply to the same one-block experiment. -/
theorem close_group (s : Finset ℂ) (hd : Small s) (hs : s.card = 13) (h : Near s) :
    let p := fun i : s => i.val
    0.0139556 < sample.real (Deep.low p) ∧
    0.0139556 < uniform.real (goodAngles p) ∧
    0.00000003859 < sample.real (goodTrials p) ∧
    0.00000003547 < sample.real (Margin.safeTrials p) ∧
    0.010573 < sample.real (Repair.attempt s) := by
  intro p
  have hcard : Fintype.card s = 13 := by rwa [Fintype.card_coe]
  have hn : 2 ≤ Fintype.card s := by omega
  have hp : ∀ i j, dist (p i) (p j) ≤ 48 := fun i j => hd _ i.property _ j.property
  have he := near_mean p Fast.all_radii Subtype.val_injective hp hcard h
  have hl := low_from_mean p hn _ he
  have hl' : 0.0139556 < sample.real (Deep.low p) := by linarith
  have hd' := direct_near Fast.all_radii s hd hs h
  rw [pass_one,pass_margin] at hd'
  exact ⟨hl',hl'.trans_le (low_to_angle p hn hcard.le),hd'.1,hd'.2,
    near_accepted p Fast.all_radii Subtype.val_injective hp hcard h⟩

theorem direct_sampler (s : Finset ℂ) (hs : s.card ≤ 13) :
    ∃ B, ∃ p : Plan s B,
      0.00000003859 < (uniform.prod (shifts B)).real (successful B 1 (fun _ => id)) ∧
      0.00000003547 < (uniform.prod (shifts B)).real (successful B Margin.radius (fun _ => id)) ∧
      ∀ u ∈ successful B 1 (fun _ : B => @id ℝ),
        let C := centres p (fun _ => id) u
        C.card ≤ s.card ∧
        (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ dist a b) ∧
        ∀ x ∈ s, ∃ c ∈ C, dist x c < 1 := by
  obtain ⟨B,p,hp⟩ := plan s hs
  obtain ⟨h₁,h₂⟩ := direct Fast.all_radii p hs hp (fun _ => MeasurePreserving.id uniform)
  exact ⟨B,p,h₁,h₂,fun u => realized p (fun _ => id) u le_rfl⟩

open Repair
/-- A common random angle and independent random translations, with one
possible correction per block. This includes the empty set. -/
theorem sampler (s : Finset ℂ) (hn : s.card ≤ 13) :
    ∃ B, ∃ p : Plan (shrink s) B,
      0.010573 < (uniform.prod (shifts B)).real (Test.allPass B attempt (fun _ => id)) ∧
      ∀ u ∈ Test.allPass B attempt (fun _ : B => @id ℝ), ∃ v : B → Shift,
        (∀ i, Corrected i.val u.1 (u.2 i) (v i)) ∧
        Clear s (expand (centres p (fun _ => id) (u.1,v))) := by
  have hm : (shrink s).card ≤ 13 := card_image_le.trans hn
  obtain ⟨B,p,hp⟩ := plan (shrink s) hm
  exact ⟨B,p,Many.grouped Fast.all_radii p hm hp (fun _ => MeasurePreserving.id uniform),
    sample_clear p (fun _ => id)⟩

theorem separated (s : Finset ℂ) (hn : s.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ s.card ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000 ≤ dist a b) ∧
      ∀ x ∈ s, ∃ c ∈ C, dist x c < 1-1/20000000 := by
  obtain ⟨B,p,h,hf⟩ := Many.sampler s hn
  have he : (Test.allPass B attempt (fun _ : B => @id ℝ)).Nonempty := by
    by_contra! h'
    rw [h'] at h
    norm_num [Measure.real] at h
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,_,hc⟩ := hf u hu
  exact ⟨_,hc⟩

/-- The quantitative conclusion for finite sets in the real Euclidean plane. -/
theorem cover_plane (s : Finset (EuclideanSpace ℝ (Fin 2))) (hs : s.card ≤ 13) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ s.card ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000 ≤ dist a b) ∧
      (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
      ∀ x ∈ s, ∃ c ∈ C, dist x c < 1-1/20000000 := by
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨D,hD,hsep,hcov⟩ := Many.separated (s.image e.symm) (card_image_le.trans hs)
  have sep (a) (ha : a ∈ D.image e) (b) (hb : b ∈ D.image e) (hne : a ≠ b) :
      2+1/10000000 ≤ dist a b := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    rw [e.dist_map]
    exact hsep u hu v hv (fun he => hne (congrArg e he))
  refine ⟨D.image e,card_image_le.trans (hD.trans card_image_le),sep,?_,?_⟩
  · intro a ha b hb hne
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    have h₁ := Metric.mem_closedBall.mp hxa
    have h₂ := Metric.mem_closedBall.mp hxb
    rw [dist_comm] at h₁
    linarith [sep a ha b hb hne,dist_triangle a x b]
  · intro x hx
    obtain ⟨c,hc,hh⟩ := hcov _ (mem_image_of_mem e.symm hx)
    exact ⟨e c,mem_image_of_mem _ hc,by rwa [← e.symm.dist_map,e.symm_apply_apply]⟩

/-- At most thirteen closed unit disks with positive clearance. -/
theorem plane (p : Fin 13 → EuclideanSpace ℝ (Fin 2)) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ 13 ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000 ≤ dist a b) ∧
      (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
      ∀ i, ∃ c ∈ C, dist (p i) c < 1-1/20000000 := by
  have hn : (univ.image p).card ≤ 13 := card_image_le.trans (by simp)
  obtain ⟨C,hc,hd,hsep,hcov⟩ := Many.cover_plane (univ.image p) hn
  exact ⟨C,hc.trans hn,hd,hsep,fun i => hcov (p i) (mem_image_of_mem p (mem_univ i))⟩

section
open Repeat

lemma pow64 : (0.989427:ℝ)^64 ≤ 0.50648 := by norm_num

lemma fail1024 : (0.989427:ℝ)^1024 < 0.0000188 := by
  rw [show (1024:ℕ) = 64*16 by decide, pow_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) pow64 16) (by norm_num)

lemma fail4096 : (0.989427:ℝ)^4096 < 13/10^20 := by
  rw [show (4096:ℕ) = 64*64 by decide, pow_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) pow64 64) (by norm_num)

theorem repeated (s : Finset ℂ) (hs : s.card ≤ 13) :
    ∃ B, ∃ p : Plan (Repair.shrink s) B,
      0.010573 < (draw B).real (good B) ∧
      (∀ n : ℕ, 0 < n → 1 - 0.989427^n < (iid (draw B) n).real (hit (good B) n)) ∧
      0.9999812 < (iid (draw B) 1024).real (hit (good B) 1024) ∧
      1 - 13/10^20 < (iid (draw B) 4096).real (hit (good B) 4096) ∧
      ∀ n (u : Fin n → ℝ × (B → Shift)), u ∈ hit (good B) n →
        ∃ i : Fin n, ∃ v : B → Shift,
          (∀ j, Repair.Corrected j.val (u i).1 ((u i).2 j) (v j)) ∧
          Repair.Clear s (Repair.expand (centres p (fun _ => id) ((u i).1,v))) := by
  obtain ⟨B,p,hq,hc⟩ := Many.sampler s hs
  change 0.010573 < (draw B).real (good B) at hq
  have hb (n : ℕ) (hn : 0 < n) :
      1 - 0.989427^n < (iid (draw B) n).real (hit (good B) n) := by
    rw [Repeat.probability _ (good_meas B)]
    apply sub_lt_sub_left
    exact pow_lt_pow_left₀ (by linarith : 1 - (draw B).real (good B) < 0.989427)
      (by rw [← complement _ (good_meas B)]; exact measureReal_nonneg) hn.ne'
  refine ⟨B,p,hq,hb,lt_trans ?_ (hb 1024 (by decide)),lt_trans ?_ (hb 4096 (by decide)),?_⟩
  · rw [lt_sub_comm]
    exact lt_of_lt_of_le fail1024 (by norm_num)
  · exact sub_lt_sub_left fail4096 _
  · rintro n u ⟨i,hi⟩
    exact ⟨i,hc (u i) hi⟩

end

end Inaba13.Many
