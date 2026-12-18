import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! The only graph-theoretic estimate used below. Points are complex numbers
with the Euclidean distance. The 4-point lemma uses a vanishing 3×3 Gram
determinant, avoiding any general-position or convex-hull assumptions. -/
noncomputable section
open Finset
namespace Inaba13

def critical (r : ℝ) : Prop := 63 / 32 ≤ r ∧ r ≤ 65 / 32

private def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

private lemma dot_sq (z : ℂ) : dot z z = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rfl

private lemma dot_diff (x y : ℂ) :
    dot (x - y) (x - y) = dot x x + dot y y - 2 * dot x y := by
  simp only [dot, Complex.sub_re, Complex.sub_im]
  ring

private lemma gram_zero (x y z : ℂ) :
    dot x x * dot y y * dot z z + 2 * dot x y * dot x z * dot y z =
    dot x x * dot y z ^ 2 + dot y y * dot x z ^ 2 + dot z z * dot x y ^ 2 := by
  unfold dot
  ring

private lemma critical_sq {x y : ℂ} (h : critical (dist x y)) :
    3.87 ≤ dot (x - y) (x - y) ∧ dot (x - y) (x - y) ≤ 4.13 := by
  rw [dot_sq, ← dist_eq_norm]
  rcases h with ⟨l,u⟩
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y)]

private lemma cross_bounds {a b c : ℂ} (ha : critical (dist a c))
    (hb : critical (dist b c)) (hab : critical (dist a b)) :
    1.8 ≤ dot (a-c) (b-c) ∧ dot (a-c) (b-c) ≤ 2.2 := by
  have h := dot_diff (a-c) (b-c)
  rw [sub_sub_sub_cancel_right] at h
  constructor <;> linarith [critical_sq ha, critical_sq hb, critical_sq hab]

theorem four_points (a b c d : ℂ) (ab : critical (dist a b))
    (ac : critical (dist a c)) (ad : critical (dist a d))
    (bc : critical (dist b c)) (bd : critical (dist b d))
    (cd : critical (dist c d)) : False := by
  obtain ⟨al, au⟩ := critical_sq ad
  obtain ⟨bl, bu⟩ := critical_sq bd
  obtain ⟨cl, cu⟩ := critical_sq cd
  obtain ⟨xl, xu⟩ := cross_bounds ad bd ab
  obtain ⟨yl, yu⟩ := cross_bounds ad cd ac
  obtain ⟨zl, zu⟩ := cross_bounds bd cd bc
  have lhs : (3.87:ℝ)*3.87*3.87 + 2*1.8*1.8*1.8 ≤
      dot (a-d) (a-d) * dot (b-d) (b-d) * dot (c-d) (c-d) +
      2 * dot (a-d) (b-d) * dot (a-d) (c-d) * dot (b-d) (c-d) := by
    gcongr
  rw [gram_zero] at lhs
  have h := fun {x y : ℝ} (hx : x ≤ 4.13) (hy : 1.8 ≤ y) (hy' : y ≤ 2.2) =>
    show x * y ^ 2 ≤ 4.13 * 2.2 ^ 2 by gcongr
  linarith only [lhs, h au zl zu, h bu yl yu, h cu xl xu]

def criticalGraph {ι : Type*} (p : ι → ℂ) : SimpleGraph ι where
  Adj i j := critical (dist (p i) (p j))
  symm := by intro i j h; exact (dist_comm (p i) (p j)) ▸ (show critical (dist (p i) (p j)) from h)
  loopless := by intro i; simp [critical]

theorem critical_cliqueFree {ι : Type*} (p : ι → ℂ) :
    (criticalGraph p).CliqueFree 4 := by
  rw [SimpleGraph.cliqueFree_iff]
  refine ⟨fun e => ?_⟩
  have h : ∀ i j : Fin 4, i ≠ j → critical (dist (p (e i)) (p (e j))) :=
    fun _ _ hij => e.map_rel_iff.mpr hij
  exact four_points _ _ _ _ (h 0 1 (by decide)) (h 0 2 (by decide)) (h 0 3 (by decide))
    (h 1 2 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide))

open scoped Classical in
theorem edge_bound {ι : Type*} [Fintype ι] (p : ι → ℂ) (hn : Fintype.card ι = 13) :
    (criticalGraph p).edgeFinset.card ≤ 56 := by
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 3) (critical_cliqueFree p)
  rw [hn] at h
  exact h

/- Convenient outward rounding of 1/13 - 0.01810 + the two numerical bounds. -/
open scoped Classical in
def budget (r : ℝ) : ℝ := if critical r then 0.0782 else 0.0718

open scoped Classical
variable {ι : Type*} [Fintype ι]

def others (i : ι) : Finset ι := univ.erase i

@[simp] lemma mem_others (i j : ι) : j ∈ others i ↔ j ≠ i := by simp [others]
@[simp] lemma others_card (i : ι) : (others i).card = Fintype.card ι - 1 := by
  simp [others]

private lemma budget_row (p : ι → ℂ) (i : ι) :
    ∑ j ∈ others i, budget (dist (p i) (p j)) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * 0.0718 + ((criticalGraph p).degree i : ℝ) * 0.0064 := by
  have hf : ((others i).filter fun j => critical (dist (p i) (p j))) =
      (criticalGraph p).neighborFinset i := by
    ext j
    rw [mem_filter, mem_others, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm,h⟩⟩
  calc
    _ = ∑ j ∈ others i, ((0.0718 : ℝ) +
          if critical (dist (p i) (p j)) then 0.0064 else 0) := by
        apply sum_congr rfl
        intro j _
        unfold budget
        split <;> norm_num
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, hf, sum_const, sum_const,
          SimpleGraph.card_neighborFinset_eq_degree, others_card, nsmul_eq_mul, nsmul_eq_mul]

theorem budget_total (p : ι → ℂ) (h2 : 2 ≤ Fintype.card ι) (h13 : Fintype.card ι ≤ 13) :
    (∑ i, ∑ j ∈ others i, budget (dist (p i) (p j))) <
    0.994 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  by_cases heq : Fintype.card ι = 13
  · simp_rw [budget_row]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← sum_mul, ← Nat.cast_sum,
        SimpleGraph.sum_degrees_eq_twice_card_edges, heq]
    have h : ((criticalGraph p).edgeFinset.card : ℝ) ≤ 56 := by exact_mod_cast edge_bound p heq
    generalize (criticalGraph p).edgeFinset.card = m at h ⊢
    norm_num only [Nat.cast_mul, Nat.cast_ofNat, show 13 - 1 = (12:ℕ) by decide]
    linarith
  · have lt : (Fintype.card ι : ℝ) ≤ 12 := by exact_mod_cast (show Fintype.card ι ≤ 12 by omega)
    have pos : (0:ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
    calc
      _ ≤ ∑ i : ι, ∑ _j ∈ others i, (0.0782:ℝ) := by
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => by unfold budget; split <;> norm_num
      _ = (Fintype.card ι : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) * 0.0782) := by
        simp only [sum_const, nsmul_eq_mul, others_card, card_univ]
      _ < _ := by nlinarith

end Inaba13
