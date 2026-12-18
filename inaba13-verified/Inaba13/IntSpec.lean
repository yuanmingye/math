import Inaba13.Witness
import Inaba13.Lattice

/-!
The executable certificate is equivalent to the specified real-distance
bounds. Its soundness is completely independent of the integral tables.
-/
noncomputable section
namespace Inaba13.Witness
open Finset
open scoped Classical
set_option maxHeartbeats 900000

def decode (d : ℤ) (p : Point) : ℂ := ⟨p.1 / (d:ℝ),p.2 / (d:ℝ)⟩
def grid := decode scale

def Geometry {ι : Type*} (p : ι → ℂ) (c : ι → Point) : Prop :=
  (∀ i, dist (p i) (grid (c i)) < 1 - 4/100000000) ∧
  ∀ i j, c i ≠ c j → 2 + 8/100000000 ≤ dist (grid (c i)) (grid (c j))

lemma hit_iff {d : ℤ} (hd : 0 < d) (p c : Point) :
    hit d p c = true ↔ dist (decode d p) (grid c) < 1 - 4/100000000 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold hit
  rw [decide_eq_true_eq,← Int.cast_lt (R := ℝ),
    ← sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1-4/100000000),dist_eq_norm,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,decode,grid,scale]
  push_cast
  field_simp
  constructor <;> intro h <;> linarith only [h]

lemma apart_iff (a b : Point) :
    apart a b = true ↔ (a ≠ b → 2 + 8/100000000 ≤ dist (grid a) (grid b)) := by
  by_cases h : a = b
  · simp [apart,h]
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq,h,false_or,ne_eq,not_false_eq_true,
    true_implies]
  rw [← Int.cast_le (R := ℝ), ← sq_le_sq₀
    (by norm_num : (0:ℝ) ≤ 2+8/100000000) dist_nonneg,dist_eq_norm,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,grid,decode,scale]
  push_cast
  constructor <;> intro h' <;> linarith only [h']

variable {n : ℕ} {d : ℤ} {p c : Fin n → Point}

theorem check_iff : check d p c = true ↔ 0 < d ∧ Geometry (decode d ∘ p) c := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    true_implies]
  refine and_congr_right fun hd => ?_
  simp only [hit_iff hd,apart_iff,Geometry,Function.comp_apply,forall_and]

/-- This conclusion also works for larger inputs whenever the check passes. -/
theorem counted (h : check d p c = true) :
    ∃ C : Finset ℂ, C.card ≤ (univ.image c).card ∧
      (C : Set ℂ).PairwiseDisjoint (fun z => Metric.closedBall z 1) ∧
      ∀ i, ∃ z ∈ C, dist (decode d (p i)) z < 1 := by
  obtain ⟨_,hh,ha⟩ := check_iff.mp h
  refine ⟨univ.image (grid ∘ c),?_,?_,fun i =>
    ⟨grid (c i),mem_image_of_mem (grid ∘ c) (mem_univ i),lt_trans (hh i) (by norm_num)⟩⟩
  · rw [← Finset.image_image]
    exact card_image_le
  intro x hx y hy hxy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hn : c i ≠ c j := fun e => hxy (congrArg grid e)
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  have h₁ := Metric.mem_closedBall.mp hz
  have h₂ := Metric.mem_closedBall.mp hz'
  rw [dist_comm] at h₁
  simp only [Function.comp_apply] at h₁ h₂
  linarith only [ha i j hn,h₁,h₂,dist_triangle (grid (c i)) z (grid (c j))]

theorem sound (h : check d p c = true) :
    ∃ C : Finset ℂ, C.card ≤ n ∧
      (C : Set ℂ).PairwiseDisjoint (fun z => Metric.closedBall z 1) ∧
      ∀ i, ∃ z ∈ C, dist (decode d (p i)) z < 1 := by
  obtain ⟨C,hc,hd,hp⟩ := counted h
  exact ⟨C,hc.trans (card_image_le.trans (by simp)),hd,hp⟩

end Inaba13.Witness
