import Inaba13.MarginCover
import Inaba13.Search
import Inaba13.Repeat
import Inaba13.RatExamples
import Inaba13.Ledger

/-! The unconditional theorem is `Inaba13.thirteen`. We also retain
the earlier conditional interfaces below for comparison. -/
noncomputable section
namespace Inaba13
open Finset
open scoped Classical

/-- At most thirteen closed unit disks, pairwise disjoint even on their
boundaries, with each input point strictly inside one of the disks. -/
def DiskCover13 (p : Fin 13 → ℂ) : Prop :=
  ∃ C : Finset ℂ, C.card ≤ 13 ∧
    (C : Set ℂ).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
    ∀ i, ∃ c ∈ C, p i ∈ Metric.ball c 1

theorem strict_cover (p : Fin 13 → ℂ) (h : Covered (univ.image p)) : DiskCover13 p := by
  obtain ⟨C,hsep,hcov⟩ := h
  choose f hf hf' using fun i => hcov (p i) (mem_image_of_mem p (mem_univ i))
  let U := {r : ℝ | ∀ i, dist (p i) ((r:ℂ)*f i) < 1}
  have hopen : IsOpen U := by
    unfold U
    rw [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (continuous_const.dist (Complex.continuous_ofReal.mul continuous_const))
      continuous_const
  have hu : (1:ℝ) ∈ U := by
    intro i
    simpa using hf' i
  have hc : (1:ℝ) ∈ closure (Set.Ioi (1:ℝ)) := by simp [closure_Ioi]
  obtain ⟨r,hr,hr'⟩ := mem_closure_iff.mp hc U hopen hu
  change (1:ℝ) < r at hr'
  let g (i : Fin 13) := (r:ℂ)*f i
  refine ⟨univ.image g, card_image_le.trans (by simp), ?_,
    fun i => ⟨g i,mem_image_of_mem g (mem_univ i),hr i⟩⟩
  intro a ha b hb hab
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have hne : f i ≠ f j := fun e => hab (by unfold g; rw [e])
  have hdist : 2 < dist (g i) (g j) := by
    unfold g
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ r),← dist_eq_norm]
    nlinarith [hsep _ (hf i) _ (hf j) hne]
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have h1 := Metric.mem_closedBall.mp hxi
  have h2 := Metric.mem_closedBall.mp hxj
  rw [dist_comm] at h1
  linarith [dist_triangle (g i) x (g j)]

open MeasureTheory in
/-- The capped first moment, with an explicit correction for simultaneous
deep holes. Unlike the angle and sampling theorems, this score is defined
for a family of distinct points with at least two members. -/
theorem thirteen_moment {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    (∫ u, Deep.cap p u ∂sample) < 0.99366 * ((Fintype.card ι - 1 : ℕ):ℝ) ∧
      0.00634 < sample.real (Deep.low p) :=
  ⟨Deep.capped_mean Fast.all_radii p hp hd hn hm, Deep.low_probability Fast.all_radii p hp hd hn hm⟩

/-- The rotation bound allows choosing the translation after seeing the angle.
The joint bound samples the rotation and both translation coordinates
independently. Repeated points are allowed in both bounds. -/
theorem thirteen_probability {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (hd : ∀ i j, dist (p i) (p j) ≤ 48) (hm : Fintype.card ι ≤ 13) :
    0.00634 < uniform.real (goodAngles p) ∧
    0.0000000108 < sample.real (goodTrials p) :=
  Joint.arbitrary Fast.all_radii p hd hm

/-- Arbitrary finite sets of at most thirteen points. -/
theorem cover_le_thirteen (s : Finset ℂ) (hs : s.card ≤ 13) : Covered s :=
  Wide.cover Fast.all_radii s hs

/-- Thirteen points, with possible repetitions and no diameter restriction,
are strictly covered by at most thirteen pairwise disjoint closed unit disks. -/
theorem thirteen (p : Fin 13 → ℂ) : DiskCover13 p :=
  strict_cover p (cover_le_thirteen (univ.image p) (card_image_le.trans (by simp)))

/-- A direct version in the real Euclidean plane, with no project-specific
predicate in its statement. The coordinate isometry is the basis (1, i). -/
theorem thirteen_plane (p : Fin 13 → EuclideanSpace ℝ (Fin 2)) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ 13 ∧
      (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
      ∀ i, ∃ c ∈ C, dist (p i) c < 1 := by
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨C, hc, hd, hp⟩ := thirteen (fun i => e.symm (p i))
  refine ⟨C.image e, card_image_le.trans hc, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    have huv : u ≠ v := fun h => hab (congrArg e h)
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    refine Set.disjoint_left.mp (hd hu hv huv)
      (show e.symm x ∈ Metric.closedBall u 1 from ?_) ?_
    · rw [Metric.mem_closedBall, ← e.dist_map, e.apply_symm_apply]
      exact Metric.mem_closedBall.mp h₁
    · rw [Metric.mem_closedBall, ← e.dist_map, e.apply_symm_apply]
      exact Metric.mem_closedBall.mp h₂
  · intro i
    obtain ⟨c, h, h'⟩ := hp i
    refine ⟨e c, mem_image_of_mem e h, ?_⟩
    rw [← e.symm.dist_map, e.symm_apply_apply]
    exact Metric.mem_ball.mp h'

/-- Quantitative clearance, again with no diameter restriction. -/
theorem cover_with_margin (s : Finset ℂ) (hn : s.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ s.card ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000 ≤ dist a b) ∧
      ∀ x ∈ s, ∃ c ∈ C, dist x c < 1-1/20000000 :=
  Repair.separated Fast.all_radii s hn

/-- Random lattice packing with radius reduced by 10⁻¹⁰. -/
theorem probability_with_margin {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (hd : ∀ i j, dist (p i) (p j) ≤ 48) (hm : Fintype.card ι ≤ 13) :
    0.00000000768 < sample.real (Margin.safeTrials p) :=
  Margin.probability p Fast.all_radii hd hm

/-- The quantitative conclusion for finite sets in the real Euclidean plane. -/
theorem cover_plane (s : Finset (EuclideanSpace ℝ (Fin 2))) (hs : s.card ≤ 13) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ s.card ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000 ≤ dist a b) ∧
      (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
      ∀ x ∈ s, ∃ c ∈ C, dist x c < 1-1/20000000 := by
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨D,hD,hsep,hcov⟩ := cover_with_margin (s.image e.symm) (card_image_le.trans hs)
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

open MeasureTheory in
/-- For arbitrary diameters, partition the input before any random choices.
Translations are independent. Each rotation only needs a uniform marginal.
The resulting event gives actual centres by `Groups.realized`. -/
theorem thirteen_grouped (s : Finset ℂ) (hs : s.card ≤ 13) :
    ∃ B, Groups.Plan s B ∧
      ∀ {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
        (θ : B → A → ℝ), (∀ i, MeasurePreserving (θ i) μ uniform) →
        Groups.Bounds μ B θ := by
  obtain ⟨B,p⟩ := Groups.decompose s hs
  refine ⟨B,p,?_⟩
  intro A _ μ _ θ hθ
  exact Groups.coupled Fast.all_radii p hs hθ

open MeasureTheory Groups in
/-- The sampled and slightly expanded centres have uniform clearance for every
successful trial at the smaller radius, with no restriction on the input. -/
theorem thirteen_sampler (s : Finset ℂ) (hs : s.card ≤ 13) :
    ∃ B, ∃ p : Plan (Margin.shrink s) B, Bounds uniform B (fun _ => id) ∧
    Bounds (Measure.pi (fun _ : B => uniform)) B (fun i => Function.eval i) ∧
    ∀ u ∈ successful B Margin.radius (fun _ : B => @id ℝ),
      Margin.Clear s (Margin.expand (centres p (fun _ => id) u)) :=
  Margin.sampler Fast.all_radii s hs

open MeasureTheory Groups in
/-- One projected translation per block, using a single shared angle.
Each correction has length below 0.027001. -/
theorem thirteen_repaired (s : Finset ℂ) (hs : s.card ≤ 13) :
    ∃ B, ∃ p : Plan (Repair.shrink s) B,
      0.0029574 < (uniform.prod (shifts B)).real (Test.allPass B Repair.attempt (fun _ => id)) ∧
      ∀ u ∈ Test.allPass B Repair.attempt (fun _ : B => @id ℝ), ∃ v : B → Shift,
        (∀ i, Repair.Corrected i.val u.1 (u.2 i) (v i)) ∧
        Repair.Clear s (Repair.expand (centres p (fun _ => id) (u.1,v))) :=
  Repair.sampler Fast.all_radii s hs

open MeasureTheory Groups in
/-- Independent trials with a single shared angle within each trial. One
accepted trial suffices. The bound 0.9999946 applies to 4096 trials. -/
theorem thirteen_repeated (s : Finset ℂ) (hs : s.card ≤ 13) :
    ∃ B, ∃ p : Plan (Repair.shrink s) B,
      (∀ n : ℕ, 0 < n →
        1 - 0.9970426^n < (Repeat.iid (Repeat.draw B) n).real (Repeat.hit (Repeat.good B) n)) ∧
      0.9999946 < (Repeat.iid (Repeat.draw B) 4096).real (Repeat.hit (Repeat.good B) 4096) ∧
      ∀ n (u : Fin n → ℝ × (B → Shift)), u ∈ Repeat.hit (Repeat.good B) n →
        ∃ i : Fin n, ∃ v : B → Shift,
          (∀ j, Repair.Corrected j.val (u i).1 ((u i).2 j) (v j)) ∧
          Repair.Clear s (Repair.expand (centres p (fun _ => id) ((u i).1,v))) :=
  Repeat.many Fast.all_radii s hs

/-- The *input* may be arbitrary real points, but all centres can be
chosen on the same grid with step 10⁻⁸. A repeated output uses one disk. -/
theorem thirteen_grid {ι : Type*} [Fintype ι] (p : ι → ℂ) (hn : Fintype.card ι ≤ 13) :
    ∃ c : ι → ℤ × ℤ, Witness.Geometry p c :=
  Witness.lattice Fast.all_radii p hn

/-- Correctness of a computable search, for *every* proposed hint.
The finite fallback has an impractical worst-case running time. -/
theorem thirteen_solve {n : ℕ} (hn : n ≤ 13) (d : ℤ) (hd : 0 < d)
    (p hint : Fin n → ℤ × ℤ) : Witness.check d p (Witness.solve d p hint) = true :=
  Witness.correct Fast.all_radii hn d hd p hint

/-- Verified integer witnesses for every rational input of size at most 13. -/
theorem thirteen_rational {n : ℕ} (hn : n ≤ 13) (d : ℤ) (hd : 0 < d)
    (p : Fin n → ℤ × ℤ) : ∃ c, Witness.check d p c = true :=
  Witness.complete Fast.all_radii hn d hd p

/-- The conditional 13-point theorem. -/
theorem thirteen_of_table (checked : TableBounds) (p : Fin 13 → ℂ) : DiskCover13 p :=
  strict_cover p (cover_of_table checked (univ.image p) (card_image_le.trans (by simp)))

/-- The short-range rows of TableBounds are proved in ShortRings. -/
theorem thirteen_of_remaining (h : RemainingBounds) (p : Fin 13 → ℂ) : DiskCover13 p :=
  thirteen_of_table (table_iff_remaining.mpr h) p

/-- An alternative interface requiring only integral bounds for visited
representatives and integer inequalities on one twelfth of each circle. -/
theorem thirteen_of_checks (h : Fixed.Checks) (p : Fin 13 → ℂ) : DiskCover13 p :=
  thirteen_of_table (Fixed.table_of_checks h) p

/-- A third route checks finite one-dimensional partitions and the
corresponding integer sums. This interface refers to the original grid. -/
theorem thirteen_of_partitions (h : Area.Partitions) (p : Fin 13 → ℂ) : DiskCover13 p :=
  thirteen_of_table (Area.table_of_partitions h) p

/-- The first five intervals are handled by small_radius. -/
theorem thirteen_of_last_three (h : LastThree) (p : Fin 13 → ℂ) : DiskCover13 p :=
  strict_cover p (cover_of_annulus (annulus_of_last_three h) (univ.image p)
    (card_image_le.trans (by simp)))

/-- Here the original stride sums are an explicit hypothesis. -/
theorem thirteen_of_stride (h : Stride.Remaining) (p : Fin 13 → ℂ) : DiskCover13 p :=
  strict_cover p (cover_of_annulus (annulus_of_stride h) (univ.image p)
    (card_image_le.trans (by simp)))

theorem thirteen_of_stride_tables (h : Stride.Tables) (p : Fin 13 → ℂ) : DiskCover13 p :=
  strict_cover p (cover_of_annulus (annulus_of_tables h) (univ.image p)
    (card_image_le.trans (by simp)))

theorem thirteen_of_stride_partitions (h : Stride.Partitions) (p : Fin 13 → ℂ) :
    DiskCover13 p :=
  strict_cover p (cover_of_annulus (annulus_of_partitions h) (univ.image p)
    (card_image_le.trans (by simp)))

/-- The earlier rational reflection interface on the original stride grid. -/
theorem thirteen_of_book {b : Reflect.Book} (h : Reflect.accepts b = true)
    (p : Fin 13 → ℂ) : DiskCover13 p :=
  strict_cover p (cover_of_annulus (Reflect.sound h) (univ.image p)
    (card_image_le.trans (by simp)))

/-- Either the geometric conclusion holds or an explicit integral
inequality in the table must fail. This disjunction has no hypotheses. -/
theorem obstruction (p : Fin 13 → ℂ) : DiskCover13 p ∨ ¬ TableBounds := by
  by_cases h : TableBounds
  · exact Or.inl (thirteen_of_table h p)
  · exact Or.inr h

end Inaba13
