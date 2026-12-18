import Inaba13.Mesh

/-! Interface to the outstanding integral bounds. These are finite families
of explicit integrals, not merely checks that a list of decimals is small. -/
noncomputable section
namespace Inaba13

def RingBounds (L p Q m : ℕ) : Prop :=
  ∀ q : ℕ, p ≤ q → q < Q → meshSum L Q q ≤ 24*(Q:ℝ)*((m:ℝ)/10000000)

/-- The only external mathematical input to the end-to-end implication.
The final column is the outward-rounded integer reported by external/uniform.cpp. -/
def TableBounds : Prop :=
  RingBounds 1048576 128 512 0 ∧
  RingBounds 262144 128 512 0 ∧
  RingBounds 65536 128 512 0 ∧
  RingBounds 16384 128 512 0 ∧
  RingBounds 4096 128 256 84690 ∧
  RingBounds 2048 128 4032 127923 ∧
  RingBounds 8192 16128 16640 192696 ∧
  RingBounds 2048 4160 98304 114672

lemma RingBounds.bound {L p Q m : ℕ} (h : RingBounds L p Q m)
    (hl : 0 < L) (hp : p < Q) {r : ℝ} (hr : (p:ℝ)/L ≤ r) (hu : r ≤ (Q:ℝ)/L) :
    circleCorrection r ≤ (m:ℝ)/10000000 := by
  have hl' : 0 < (L:ℝ) := by exact_mod_cast hl
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  rw [div_le_iff₀ hl'] at hr
  rw [le_div_iff₀ hl'] at hu
  let q := min ⌊r * L⌋₊ (Q-1)
  have hqlo : p ≤ q := le_min (Nat.le_floor hr) (by omega)
  have hqhi : q < Q := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hx : (q:ℝ)/L ≤ r := by
    rw [div_le_iff₀ hl']
    have hf : (q:ℝ) ≤ (⌊r * L⌋₊:ℝ) := by exact_mod_cast (min_le_left ⌊r * L⌋₊ (Q-1))
    exact hf.trans (Nat.floor_le ((Nat.cast_nonneg p).trans hr))
  have hy : r ≤ ((q:ℝ)+1)/L := by
    rw [le_div_iff₀ hl']
    unfold q
    rcases min_choice ⌊r * L⌋₊ (Q-1) with he|he
    · rw [he]; exact (Nat.lt_floor_add_one _).le
    · rw [he,Nat.cast_sub (show 1 ≤ Q by omega),Nat.cast_one,sub_add_cancel]
      exact hu
  apply (mesh_upper hl hqhi hx hy).trans
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 24*(Q:ℝ)),mul_comm ((m:ℝ)/10000000)]
  exact h _ hqlo hqhi

theorem annulus_of_table (h : TableBounds) : AnnulusEstimate := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  intro r hr hu
  have hmin : 0.0129 ≤ ceilingPair r := by unfold ceilingPair; split <;> norm_num
  by_cases e0 : r ≤ 1/2048
  · apply le_trans (h0.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    norm_num; exact le_trans (by norm_num) hmin
  by_cases e1 : r ≤ 1/512
  · apply le_trans (h1.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    norm_num; exact le_trans (by norm_num) hmin
  by_cases e2 : r ≤ 1/128
  · apply le_trans (h2.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    norm_num; exact le_trans (by norm_num) hmin
  by_cases e3 : r ≤ 1/32
  · apply le_trans (h3.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    norm_num; exact le_trans (by norm_num) hmin
  by_cases e4 : r ≤ 1/16
  · apply le_trans (h4.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    exact le_trans (by norm_num) hmin
  by_cases e5 : r ≤ 63/32
  · apply le_trans (h5.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    exact le_trans (by norm_num) hmin
  by_cases e6 : r ≤ 65/32
  · apply le_trans (h6.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    have hc : critical r := ⟨by linarith,e6⟩
    unfold ceilingPair
    rw [if_pos hc]
    norm_num
  · apply le_trans (h7.bound (by decide) (by decide) (r := r) (by norm_num; linarith)
      (by norm_num; linarith))
    exact le_trans (by norm_num) hmin

theorem cover_of_table (checked : TableBounds) (s : Finset ℂ) (hs : s.card ≤ 13) :
    Covered s := cover_of_annulus (annulus_of_table checked) s hs

/-- Unconditional obstruction: a counterexample forces failure of at least
one of the specified inequalities on the mesh. -/
theorem counterexample_refutes_table (s : Finset ℂ) (hs : s.card ≤ 13) (h : ¬ Covered s) :
    ¬ TableBounds := fun check => h (cover_of_table check s hs)

end Inaba13
