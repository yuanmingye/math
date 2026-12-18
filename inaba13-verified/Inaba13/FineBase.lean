import Inaba13.Base

/-!
A sharper base probability. Use lower approximations to the two square
roots in a vertical section. Only their squared inequalities are needed.
Symmetry and the zero width at x = 3/10 reduce the work to 1920 trapezoids.
-/
noncomputable section
namespace Inaba13.Fine
open MeasureTheory Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

def N : ℕ := 6400
def D : ℕ := 30000000000
def height (i : ℕ) : ℕ := ((79*N*N - 75*i*i)*D*D)/(225*N*N)
def guess (x : ℕ) := Nat.rec (motive := fun _ => ℕ) D
  (fun _ a => (a + x / a)/2) 9

def lo (i : ℕ) : ℕ :=
  let x := height i
  let a := guess x
  if a*a ≤ x then a else if (a-1)*(a-1) ≤ x then a-1 else 0

lemma lo_sq (i : ℕ) : lo i * lo i ≤ height i := by
  unfold lo
  dsimp only
  split
  · assumption
  · split
    · assumption
    · simp
def w (i : ℕ) : ℕ := D - (lo i + lo (N-i))
def acc (m : ℕ) : ℕ := Nat.rec 0 (fun i r => r + (w i + w (i+1))) m

theorem numeric : acc 1920 = 11290796200280 ∧ w 1920 = 0 := by decide +kernel

def node (i : ℕ) : ℝ := i / 6400

lemma lower (i : ℕ) (hi : i ≤ N) : (lo i : ℝ)/30000000000 ≤ cap (node i) := by
  have hh : 75*i*i ≤ 79*N*N :=
    Nat.mul_le_mul (Nat.mul_le_mul (by decide) hi) hi
  have h : lo i * lo i * (225*N*N) ≤ (79*N*N - 75*i*i)*D*D :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 225*N*N)).mp (lo_sq i)
  have ht := (Nat.cast_le (α := ℝ)).mpr h
  push_cast [Nat.cast_sub hh] at ht
  apply Real.le_sqrt_of_sq_le
  norm_num [node,D,N] at ht ⊢
  linarith only [ht]

lemma line (i : ℕ) (hi : i ≤ N) : width (node i) ≤ (w i : ℝ)/30000000000 := by
  have he : node (N-i) = 1 - node i := by
    unfold node
    rw [Nat.cast_sub hi]
    norm_num [N]
    ring
  have hu := lower (N-i) (Nat.sub_le _ _)
  rw [he] at hu
  have hc : D ≤ w i + (lo i + lo (N-i)) := Nat.sub_le_iff_le_add.mp le_rfl
  have ht := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at ht
  norm_num [D] at ht
  exact max_le (by linarith only [hu,lower i hi,ht]) (by positivity)

lemma sum_eq (m : ℕ) : ∑ i ∈ range m, (w i + w (i+1)) = acc m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ,ih]; rfl

lemma area (i : ℕ) (hi : i < 1920) :
    (∫ x in node i..node (i+1), width x) ≤ ((w i + w (i+1) : ℕ):ℝ) / 384000000000000 := by
  have hu : (i:ℝ) < 1920 := by exact_mod_cast hi
  have h := trapezoid (node i) (node (i+1)) (by unfold node; positivity)
    (by unfold node; push_cast; linarith) (by unfold node; push_cast; linarith)
  rw [show node (i+1) - node i = 1/6400 by unfold node; push_cast; ring] at h
  push_cast
  linarith only [h,line i (by unfold N; omega),line (i+1) (by unfold N; omega)]

lemma left : (∫ x in (0:ℝ)..(3/10:ℝ), width x) ≤ 11290796200280 / 384000000000000 := by
  have he : (∑ k ∈ range 1920, ((w k + w (k+1) : ℕ):ℝ)) = 11290796200280 := by
    rw [← Nat.cast_sum, sum_eq, numeric.1]
    norm_num
  have hi := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := node) (n := 1920) (fun _ _ => width_cont.intervalIntegrable _ _)
  rw [show node 0 = 0 by norm_num [node], show node 1920 = 3/10 by norm_num [node]] at hi
  rw [← hi, ← he, Finset.sum_div]
  exact sum_le_sum fun i h => area i (mem_range.mp h)

theorem base : baseMass ≤ 0.058806231 := by
  apply base_width.trans
  have hi (a b : ℝ) := width_cont.intervalIntegrable (μ := volume) a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (3/10)) (hi (3/10) (7/10))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (7/10)) (hi (7/10) 1)
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := 3/10) width 1
  simp only [width_symm, sub_zero, show (1:ℝ)-3/10 = 7/10 by norm_num] at hs
  have hm := trapezoid (3/10) (7/10) (by norm_num) (by norm_num) (by norm_num)
  rw [show (7/10:ℝ) = 1-3/10 by norm_num, width_symm] at hm
  have hv := line 1920 (by decide)
  rw [show node 1920 = 3/10 by norm_num [node],numeric.2] at hv
  norm_num at hv hm
  linarith only [left, h1, h2, hs, hm, hv]

end Inaba13.Fine
