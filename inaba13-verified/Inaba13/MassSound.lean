import Inaba13.Addr

/-! From kernel-checked sums of packed entries to the integral on a
continuous annulus. All choices of sector tables, rays and subdivision
trees are permitted, provided the displayed checks succeed. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Fixed Inaba13.Stride Finset MeasureTheory
set_option maxHeartbeats 1500000

variable {w : ℕ → ℕ} {L s x y n K cap q r : ℕ}

lemma tally_eq (w : ℕ → ℕ) (L q x y n : ℕ) :
    tally w L q x y n =
      ∑ i ∈ range n, query w L q (rayNumber x i) (rayNumber y i) := by
  induction n with
  | zero => rw [sum_range_zero]; rfl
  | succ n ih => rw [sum_range_succ,← ih]; rfl

lemma MassTree.valid (h : MassTree w L s x y n cap q r) :
    ∀ i < r, tally w L (q+s*i) x y n ≤ cap := by
  induction h with
  | batch q r ht =>
    intro i hi
    exact Nat.le_of_ble_eq_true
      (step_all (fun i => tally w L (q+s*i) x y n ≤ₙ cap) ht hi)
  | @append q len r _ _ hl hr =>
    intro i hi
    rcases lt_or_ge i len with h|h
    · exact hl _ h
    have hg : q+s*i = q+s*len+s*(i-len) := by
      rw [add_assoc q,← mul_add,Nat.add_sub_of_le h]
    rw [hg]
    exact hr _ (by omega)

/-- A single grid point after converting the two packed rays and
rounding in the hexagonal lattice. -/
def key (L q x y k : ℕ) :=
  rep L (site q (rayNumber x k) (rayNumber y k))

lemma sum_bound (hL : 0 < L) (q t : ℕ)
    (ht : tally w L q x y (2*K) ≤ 2*K*(S+t)) :
    (∑ k ∈ range (2*K), wt w L (key L q x y k)) ≤ 2*(K:ℤ)*t := by
  have he : (∑ k ∈ range (2*K), load w L (key L q x y k)) =
      tally w L q x y (2*K) := by
    rw [tally_eq]
    exact sum_congr rfl fun k _ => (position w hL q (rayNumber x k) (rayNumber y k)).symm
  have h : (tally w L q x y (2*K):ℤ) ≤ 2*(K:ℤ)*(S+t) := by exact_mod_cast ht
  simp only [wt,sum_sub_distrib,← Nat.cast_sum,he,sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith only [h]

def tolerance (v : Block) := tol v.L (v.d+148)

def Prepared (v : Block) (w : ℕ → ℕ) (x y : ℕ) :=
  Certified v.L (v.d+148) w ∧ checkRays v.K x y = true ∧
    MassTree w v.L v.step x y (2*v.K) (2*v.K*(S+v.target)) (v.p+v.u) v.n

lemma direction {v : Block} (hw : Good v.L (v.d+148) w) (hr : checkRays v.K x y = true)
    (hL : 0 < v.L) (hq : q < 100000) {k : ℕ} (hk : k < 2*v.K) :
    envelopeMean (polarMid v.L v.K q k) v.width ≤
      (wt w v.L (key v.L q x y k):ℝ)/10000000 := by
  obtain ⟨ho,ha,hb⟩ := rays_int hr hk
  let j := site q (rayNumber x k) (rayNumber y k)
  have hh : ‖polarMid v.L v.K q k - snap v.L j‖ ≤ 148/(128*(v.L:ℝ)) :=
    hex_error hL hq hk ho ha hb
  have he : ‖polarMid v.L v.K q k - snap v.L j‖ + v.width ≤ tolerance v := by
    unfold Block.width tolerance tol
    push_cast
    rw [add_div,add_comm ((v.d:ℝ) / _)]
    exact add_le_add hh le_rfl
  have ht := integral_mono (envelope_integrable _ _) (envelope_integrable _ _)
    (fun _ => envelope_mono he)
  refine ht.trans ?_
  obtain ⟨hj,hr'⟩ := Stride.rep_ok (tolerance v) hL j
  have hu := use_entry hw hj
  change Stride.value (tolerance v) v.L (rep v.L j).1 (rep v.L j).2 ≤ _ at hu
  rw [hr'] at hu
  exact hu

theorem Prepared.sums {v : Block} (cert : Prepared v w x y)
    (hv : v.Fit) (hd : tolerance v ≤ 1/20) : v.Sums := by
  obtain ⟨hw,hr,ht⟩ := cert
  have hl := hv.1
  have he : 0 < tol v.L (v.d+148) := by unfold tol; positivity
  have hg := hw.good hl he hd
  intro i hi
  have hq : v.index i < 100000 := lt_of_lt_of_le (Block.index_lt hi) hv.2.2.2.1
  have hsum := sum_bound (K := v.K) (w := w) (x := x) (y := y) hl (v.index i) v.target
    (by rw [show v.index i = v.p+v.u+v.step*i by unfold Block.index; omega]; exact ht.valid i hi)
  calc
    Stride.sectorSum v.width v.L v.K (v.index i) ≤
        ∑ k ∈ range (2*v.K), (wt w v.L (key v.L (v.index i) x y k):ℝ)/10000000 :=
      sum_le_sum fun k hk => direction (v := v) hg hr hl hq (mem_range.mp hk)
    _ ≤ 2*(v.K:ℝ)*((v.target:ℝ)/10000000) := by
      rw [← Finset.sum_div,← Int.cast_sum,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast hsum

end Inaba13.Fast
