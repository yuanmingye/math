import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The statements, elaborated without importing any module of the proof.
    The points need not be distinct. There is no bound on their coordinates. -/
namespace CoinTarget

def thirteen : Prop :=
  ∀ p : Fin 13 → EuclideanSpace ℝ (Fin 2),
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ 13 ∧
      (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
      ∀ i, ∃ c ∈ C, dist (p i) c < 1

def withClearance : Prop :=
  ∀ p : Fin 13 → EuclideanSpace ℝ (Fin 2),
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ 13 ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 + 1/10000000 ≤ dist a b) ∧
      (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
      ∀ i, ∃ c ∈ C, dist (p i) c < 1 - 1/20000000

def atMostThirteen : Prop :=
  ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.card ≤ 13 →
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ s.card ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 + 1/10000000 ≤ dist a b) ∧
      (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
      ∀ x ∈ s, ∃ c ∈ C, dist x c < 1 - 1/20000000

end CoinTarget
