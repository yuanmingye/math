import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Triangular lattice, nearest-centre distance, and the actual disk covering predicate. -/
noncomputable section
namespace Inaba13
open Finset

def chart (a b : ℝ) : ℂ := ⟨2*a + b, Real.sqrt 3 * b⟩
def lat (u : ℤ × ℤ) := chart u.1 u.2

lemma chart_add (a b c d : ℝ) :
    chart (a+c) (b+d) = chart a b + chart c d := by
  apply Complex.ext <;> simp [chart] <;> ring

lemma chart_surj (z : ℂ) : ∃ a b : ℝ, chart a b = z := by
  use (z.re - z.im / Real.sqrt 3) / 2, z.im / Real.sqrt 3
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  apply Complex.ext <;> simp [chart] <;> field_simp
  ring

@[simp] lemma lat_zero : lat 0 = 0 := by apply Complex.ext <;> simp [lat, chart]

lemma lat_add (u v : ℤ × ℤ) : lat (u+v) = lat u + lat v := by
  simp [lat, chart_add]

lemma lat_sub (u v : ℤ × ℤ) : lat (u-v) = lat u - lat v := by
  rw [eq_sub_iff_add_eq, ← lat_add, sub_add_cancel]

lemma lat_separated {u v : ℤ × ℤ} (h : u ≠ v) : 2 ≤ dist (lat u) (lat v) := by
  rw [dist_eq_norm, ← lat_sub]
  have hn : u - v ≠ 0 := sub_ne_zero.mpr h
  generalize u - v = w at hn ⊢
  rcases w with ⟨m,n⟩
  have hp : 1 ≤ m^2 + m*n + n^2 := by
    by_cases hm : m = 0
    · have hn' : n ≠ 0 := fun e => hn (by simp [hm,e])
      have : 0 < n^2 := sq_pos_of_ne_zero hn'
      subst m
      simpa using (show 1 ≤ n^2 by omega)
    · have ha : 0 < m^2 := sq_pos_of_ne_zero hm
      have hq : 0 < m^2 + m*n + n^2 := by nlinarith [sq_nonneg (m + 2*n)]
      omega
  have hr : (1:ℝ) ≤ (m:ℝ)^2 + (m:ℝ)*n + (n:ℝ)^2 := by exact_mod_cast hp
  have he : ‖lat (m,n)‖^2 = 4*((m:ℝ)^2 + (m:ℝ)*n + (n:ℝ)^2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [lat, chart]
    nlinarith only [congrArg (fun t : ℝ => t * (n:ℝ)^2)
      (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]
  nlinarith [norm_nonneg (lat (m,n))]

def gap (x : ℂ) := Metric.infDist x (Set.range lat)

lemma gap_cont : Continuous gap := Metric.continuous_infDist_pt _

lemma gap_le (x : ℂ) (k : ℤ × ℤ) : gap x ≤ ‖x-lat k‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (Set.mem_range_self k)

lemma nearest (x : ℂ) : ∃ k, gap x = ‖x-lat k‖ := by
  have hc : IsClosed (Set.range lat) :=
    (Metric.isClosedEmbedding_of_pairwise_le_dist (by norm_num : (0:ℝ) < 2)
      (f := lat) (fun _ _ h => lat_separated h)).isClosed_range
  obtain ⟨_, ⟨k,rfl⟩, he⟩ := hc.exists_infDist_eq_dist (Set.range_nonempty lat) x
  exact ⟨k,he.trans (dist_eq_norm _ _)⟩

lemma gap_add (x : ℂ) (k : ℤ × ℤ) : gap (x + lat k) = gap x := by
  obtain ⟨u, hu⟩ := nearest x
  obtain ⟨v, hv⟩ := nearest (x + lat k)
  apply le_antisymm
  · rw [hu]
    simpa only [lat_add, add_sub_add_right_eq_sub] using gap_le (x + lat k) (u+k)
  · rw [hv, show x + lat k - lat v = x - lat (v-k) by rw [lat_sub]; ring]
    exact gap_le _ _

/-- Every point lies in an open unit disk; distinct centers are at distance at least two. -/
def Covered (s : Finset ℂ) : Prop :=
  ∃ c : Finset ℂ, (∀ x ∈ c, ∀ y ∈ c, x ≠ y → 2 ≤ dist x y) ∧
    ∀ x ∈ s, ∃ y ∈ c, dist x y < 1

def Fits (s : Finset ℂ) : Prop :=
  ∃ z t : ℂ, ‖z‖ = 1 ∧ ∀ x ∈ s, gap (z*x+t) < 1

lemma fits_covered {s : Finset ℂ} (h : Fits s) : Covered s := by
  classical
  obtain ⟨z,t,hz,hs⟩ := h
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  choose k hk using fun x : ℂ => nearest (z*x+t)
  let f (x : ℂ) := (lat (k x) - t) / z
  refine ⟨s.image f, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    have hxy : k x ≠ k y := by intro e; apply hab; simp [f, e]
    rw [dist_eq_norm]
    unfold f
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hz, div_one, ← dist_eq_norm]
    exact lat_separated hxy
  · intro x hx
    refine ⟨f x, mem_image_of_mem f hx, ?_⟩
    have he := hs x hx
    rw [hk] at he
    rw [dist_eq_norm, show x - f x = (z*x+t-lat (k x))/z by unfold f; field_simp; ring,
      norm_div, hz, div_one]
    exact he

end Inaba13
