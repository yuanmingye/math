import Inaba13.Rows
import Inaba13.Rounding

/-!
The three families of bisectors of the triangular lattice have equations
2a+b=k, a+2b=k and a-b=k. Resolving their floors gives a closest vertex
without testing several distances. Ties may be broken arbitrarily.
-/
noncomputable section
namespace Inaba13.Fast
set_option maxHeartbeats 1500000

def hu (x y : ℕ) := hexU (floorA x y) (floorC x y)
def hv (x y : ℕ) := hexV (floorB x y) (floorC x y)
def site (q u v : ℕ) : ℤ × ℤ :=
  let x := (2*q+1)*u
  let y := (2*q+1)*v
  (hu x y,hv x y)

private lemma floor_cells (a b c : ℕ) (hc : c ≤ b)
    (ht : b+c ≤ a) (ht' : a ≤ b+c+1) :
    let i : ℤ := hexU a c
    let j : ℤ := hexV b c
    ((a:ℤ) ≤ 2*i+j ∧ 2*i+j ≤ a+1) ∧
    ((b:ℤ) ≤ i+2*j ∧ i+2*j ≤ b+1) ∧
    ((c:ℤ) ≤ i-j ∧ i-j ≤ c+1) := by
  dsimp only [hexU,hexV,Nat.add_eq,Nat.sub_eq]
  change ((a:ℤ) ≤ 2*↑((a+c+2)/3)+↑((b+1-c)/3) ∧
      2*(↑((a+c+2)/3):ℤ)+↑((b+1-c)/3) ≤ a+1) ∧
    ((b:ℤ) ≤ ↑((a+c+2)/3)+2*↑((b+1-c)/3) ∧
      (↑((a+c+2)/3):ℤ)+2*↑((b+1-c)/3) ≤ b+1) ∧
    ((c:ℤ) ≤ ↑((a+c+2)/3)-↑((b+1-c)/3) ∧
      (↑((a+c+2)/3):ℤ)-↑((b+1-c)/3) ≤ c+1)
  omega

private lemma floor_properties (x y : ℕ) (h : y ≤ x) :
    floorC x y ≤ floorB x y ∧ floorB x y + floorC x y ≤ floorA x y ∧
      floorA x y ≤ floorB x y + floorC x y + 1 := by
  change (x-y) >>> 33 ≤ (x+2*y) >>> 33 ∧ (x+2*y) >>> 33 + (x-y) >>> 33 ≤ (2*x+y) >>> 33 ∧
      (2*x+y) >>> 33 ≤ (x+2*y) >>> 33 + (x-y) >>> 33 + 1
  simp only [Nat.shiftRight_eq_div_pow]
  norm_num
  omega

private lemma near_floor (a : ℕ) (i : ℤ)
    (hi : (↑(a >>> 33) : ℤ) ≤ i ∧ i ≤ (↑(a >>> 33) : ℤ) + 1) :
    |(a:ℝ) / 8589934592 - i| ≤ 1 := by
  have hg : -(8589934592:ℤ) ≤ a - 8589934592*i ∧
      (a:ℤ) - 8589934592*i ≤ 8589934592 := by
    simp only [Nat.shiftRight_eq_div_pow] at hi
    norm_num at hi
    omega
  have hr : -(8589934592:ℝ) ≤ a - 8589934592*i ∧
      (a:ℝ) - 8589934592*i ≤ 8589934592 := by exact_mod_cast hg
  rw [abs_le]
  constructor <;> linarith

theorem faces (x y : ℕ) (h : y ≤ x) :
    let a : ℝ := (x:ℝ)/8589934592 - hu x y
    let b : ℝ := (y:ℝ)/8589934592 - hv x y
    |2*a+b| ≤ 1 ∧ |a+2*b| ≤ 1 ∧ |a-b| ≤ 1 := by
  obtain ⟨hc,ht,hk⟩ := floor_properties x y h
  obtain ⟨hf,hg,hj⟩ := floor_cells _ _ _ hc ht hk
  have h₁ := near_floor (2*x+y) (2*(hu x y:ℤ)+hv x y) hf
  have h₂ := near_floor (x+2*y) ((hu x y:ℤ)+2*hv x y) hg
  have h₃ := near_floor (x-y) ((hu x y:ℤ)-hv x y) hj
  rw [Nat.cast_sub h] at h₃
  push_cast at h₁ h₂ h₃
  dsimp only
  simp only [abs_le] at h₁ h₂ h₃ ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

private lemma hex_sq {x y : ℝ} (hx : |x| ≤ 1.0003) (hy : |y| ≤ 1.0003)
    (hd : |x-y| ≤ 1.0003) : x^2 - x*y + y^2 ≤ 1.0003^2 := by
  have hq (r : ℝ) (hr : |r| ≤ 1.0003) : r^2 ≤ 1.0003^2 := by
    nlinarith only [hr,sq_abs r,abs_nonneg r]
  by_cases h : x*y ≤ 0
  · nlinarith only [hq _ hd,h]
  by_cases hf : x^2 ≤ y^2
  · have hxy : x^2 ≤ x*y := by
      nlinarith only [h, sq_nonneg (x*y-x^2),
        mul_le_mul_of_nonneg_left hf (sq_nonneg x),sq_nonneg x]
    linarith [hq _ hy]
  have hxy : y^2 ≤ x*y := by
    nlinarith only [h, sq_nonneg (x*y-y^2),
      mul_le_mul_of_nonneg_left (le_of_not_ge hf) (sq_nonneg y),sq_nonneg y]
  linarith [hq _ hx]

lemma hex_norm {a b : ℝ} (h₁ : |2*a+b| ≤ 1.0003)
    (h₂ : |a+2*b| ≤ 1.0003) (h₃ : |a-b| ≤ 1.0003) :
    ‖chart a b‖ ≤ 148/128 := by
  have hd : |2*a+b-(a+2*b)| ≤ 1.0003 := by
    rw [show 2*a+b-(a+2*b) = a-b by ring]; exact h₃
  nlinarith only [hex_sq h₁ h₂ hd,chart_norm_sq a b]

end Inaba13.Fast
