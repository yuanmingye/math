import Inaba13.Trapezoid
import Mathlib.Tactic.IntervalCases

/-! Rational upper bounds for 25 section widths. Each square-root comparison
is checked by squaring rational numbers, using ordinary kernel proofs. -/
noncomputable section
namespace Inaba13
open MeasureTheory Finset

private def node (i : ℕ) : ℝ := (i:ℝ)/80
private def tab (i : ℕ) : ℕ :=
  [274121, 246070, 222600, 202159, 183931, 167427, 152323, 138395, 125474, 113437, 102185, 91639, 81737, 72425, 63661, 55407, 47630, 40306, 33407, 26916, 20815, 15085, 9715, 4690, 1][i]?.getD 0

private lemma upper (x a b z : ℝ) (ha : a^2 ≤ (79/75-x^2)/3)
    (hb : b^2 ≤ (79/75-(1-x)^2)/3) (hs : 1-a-b ≤ z) (hz : 0 ≤ z) : width x ≤ z := by
  have h1 : a ≤ cap x := Real.le_sqrt_of_sq_le ha
  have h2 : b ≤ cap (1-x) := Real.le_sqrt_of_sq_le hb
  exact max_le (by linarith) hz

set_option maxHeartbeats 2500000 in
private lemma node_bound (i : ℕ) (hi : i ≤ 24) :
    width (node i) ≤ (tab i:ℝ)/1000000 := by
  interval_cases i
  · apply upper _ (592546/1000000) (133333/1000000) <;> norm_num [node,tab]
  · apply upper _ (592502/1000000) (161428/1000000) <;> norm_num [node,tab]
  · apply upper _ (592370/1000000) (185030/1000000) <;> norm_num [node,tab]
  · apply upper _ (592150/1000000) (205691/1000000) <;> norm_num [node,tab]
  · apply upper _ (591842/1000000) (224227/1000000) <;> norm_num [node,tab]
  · apply upper _ (591446/1000000) (241127/1000000) <;> norm_num [node,tab]
  · apply upper _ (590962/1000000) (256715/1000000) <;> norm_num [node,tab]
  · apply upper _ (590388/1000000) (271217/1000000) <;> norm_num [node,tab]
  · apply upper _ (589726/1000000) (284800/1000000) <;> norm_num [node,tab]
  · apply upper _ (588975/1000000) (297588/1000000) <;> norm_num [node,tab]
  · apply upper _ (588134/1000000) (309681/1000000) <;> norm_num [node,tab]
  · apply upper _ (587204/1000000) (321157/1000000) <;> norm_num [node,tab]
  · apply upper _ (586183/1000000) (332080/1000000) <;> norm_num [node,tab]
  · apply upper _ (585071/1000000) (342504/1000000) <;> norm_num [node,tab]
  · apply upper _ (583868/1000000) (352471/1000000) <;> norm_num [node,tab]
  · apply upper _ (582573/1000000) (362020/1000000) <;> norm_num [node,tab]
  · apply upper _ (581186/1000000) (371184/1000000) <;> norm_num [node,tab]
  · apply upper _ (579705/1000000) (379989/1000000) <;> norm_num [node,tab]
  · apply upper _ (578131/1000000) (388462/1000000) <;> norm_num [node,tab]
  · apply upper _ (576462/1000000) (396622/1000000) <;> norm_num [node,tab]
  · apply upper _ (574697/1000000) (404488/1000000) <;> norm_num [node,tab]
  · apply upper _ (572837/1000000) (412078/1000000) <;> norm_num [node,tab]
  · apply upper _ (570878/1000000) (419407/1000000) <;> norm_num [node,tab]
  · apply upper _ (568822/1000000) (426488/1000000) <;> norm_num [node,tab]
  · apply upper _ (566666/1000000) (433333/1000000) <;> norm_num [node,tab]

private lemma area_part (i : ℕ) (hi : i < 24) :
    (∫ x in node i..node (i+1), width x) ≤ ((tab i + tab (i+1) : ℕ):ℝ) / 160000000 := by
  have hu : (i:ℝ) < 24 := by exact_mod_cast hi
  have h := trapezoid (node i) (node (i+1)) (by unfold node; positivity)
    (by unfold node; push_cast; linarith) (by unfold node; push_cast; linarith)
  rw [show node (i+1) - node i = 1/80 by unfold node; push_cast; ring] at h
  push_cast
  linarith [node_bound i (by omega),node_bound (i+1) (by omega)]

set_option maxRecDepth 4000 in
private lemma partial_width :
    (∫ x in (0:ℝ)..(3/10:ℝ), width x) ≤ 4708990 / 160000000 := by
  have he : ∑ k ∈ range 24, (tab k + tab (k+1)) = 4708990 := by decide +kernel
  have he' : (∑ k ∈ range 24, ((tab k + tab (k+1) : ℕ):ℝ)) = 4708990 := by
    rw [← Nat.cast_sum, he]
    norm_num
  have hi := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := node) (n := 24) (fun _ _ => width_cont.intervalIntegrable _ _)
  rw [show node 0 = 0 by norm_num [node], show node 24 = 3/10 by norm_num [node]] at hi
  rw [← hi, ← he', Finset.sum_div]
  exact sum_le_sum fun i h => area_part i (mem_range.mp h)

theorem width_integral_bound : (∫ x in (0:ℝ)..1, width x) ≤ 0.0589 := by
  have hi (a b : ℝ) := width_cont.intervalIntegrable (μ := volume) a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (3/10)) (hi (3/10) (7/10))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (7/10)) (hi (7/10) 1)
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := 3/10) width 1
  simp only [width_symm, sub_zero, show (1:ℝ)-3/10 = 7/10 by norm_num] at hs
  have hm := trapezoid (3/10) (7/10) (by norm_num) (by norm_num) (by norm_num)
  rw [show (7/10:ℝ) = 1-3/10 by norm_num, width_symm] at hm
  have hv := node_bound 24 le_rfl
  rw [show node 24 = 3/10 by norm_num [node], show tab 24 = 1 by decide] at hv
  norm_num at hv
  norm_num at hm
  linarith only [partial_width, h1, h2, hs, hm, hv]

end Inaba13
