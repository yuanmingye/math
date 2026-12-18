import Inaba13.Midpoint

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/-- The middle of any horizontal lattice edge is equivalent to A. -/
theorem odd_bound {c : ℂ} {δ : ℝ} {m : ℕ}
    (h : ‖c-(((2*(m:ℝ)+1):ℝ):ℂ)‖ + δ ≤ 1/20) :
    envelopeMean c δ ≤ 1/128 := by
  have he : lat (m,0) + A = (((2*(m:ℝ)+1):ℝ):ℂ) := by
    apply Complex.ext <;> simp [lat,chart,A]
  have hp := Fixed.periodic (c-lat (m,0)) (m,0) δ
  rw [sub_add_cancel] at hp
  rw [hp]
  apply midpoint_bound
  rwa [sub_sub,he]

lemma rot_close {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/64) : ‖rot t - 1‖ ≤ 9*t := by
  let z := ((2*Real.pi*t:ℝ):ℂ)*Complex.I
  have hz : ‖z‖ ≤ 8*t := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) ht
  have h₁ := Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖z‖ ≤ 1)
  have h₂ := norm_add_le (Complex.exp z-1-z) z
  rw [sub_add_cancel] at h₂
  change ‖Complex.exp z-1‖ ≤ _
  nlinarith [norm_nonneg z]

/-- A block of samples in the two largest radial ranges. The inequality
is for the actual representative used by the integer sums. -/
theorem window {Q q i m : ℕ} (hQ : 0 < Q) (hQ' : Q ≤ 100000) (hq : q < Q)
    (hl : 2048*(2*m+1) ≤ q+40) (hu : q < 2048*(2*m+1)+40)
    (hi : 450*(q+1)*(i+1) ≤ 24*Q*2048) (hs : i < 2*Q) :
    let k := Fixed.rep 2048 (Fixed.location Q q i)
    Fixed.value 2048 k.1 k.2 ≤ 1/128 := by
  dsimp only
  rw [(Fixed.rep_ok (L := 2048) (by decide) (Fixed.location Q q i)).2]
  let r := ((q:ℝ)+1/2)/2048
  let t := mid Q i
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hlo : 2048*(2*(m:ℝ)+1) ≤ q+40 := by exact_mod_cast hl
  have hhi : (q:ℝ)+1 ≤ 2048*(2*(m:ℝ)+1)+40 := by exact_mod_cast hu
  have h₁ : 450*((q:ℝ)+1)*(i+1) ≤ 24*Q*2048 := by exact_mod_cast hi
  have hr : |r-(2*(m:ℝ)+1)| ≤ 1/50 := by unfold r; rw [abs_le]; constructor <;> linarith
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hr' : 0.9 ≤ r := by unfold r; linarith
  have ht : 0 ≤ t := by unfold t mid; positivity
  have htr : 450*r*t ≤ 1 := by
    unfold r t mid; field_simp
    linarith [Nat.cast_nonneg (α := ℝ) q,Nat.cast_nonneg (α := ℝ) i]
  have ht' : t ≤ 1/64 := by nlinarith only [hr',ht,htr]
  have hz : ‖polarMid 2048 Q q i - (r:ℂ)‖ ≤ 1/50 := by
    have he : polarMid 2048 Q q i - (r:ℂ) = (rot t-1)*(r:ℂ) := by
      rw [sub_mul,one_mul]; unfold polarMid t r; push_cast; rfl
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_right (rot_close ht ht') (by linarith : 0 ≤ r)).trans
      (by linarith)
  have hw := rounding_slack (L := 2048) (by decide)
    (Fixed.sample_snaps (by decide) (lt_of_lt_of_le hq hQ') hs)
  let k := Fixed.location Q q i
  have hdist : ‖snap 2048 k - polarMid 2048 Q q i‖ ≤ 0.002 := by
    rw [norm_sub_rev]
    unfold radiusErr tolerance at hw
    norm_num at hw
    unfold k; linarith
  have ha : ‖(r:ℂ)-(((2*(m:ℝ)+1):ℝ):ℂ)‖ ≤ 1/50 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact hr
  change envelopeMean (snap 2048 k) (tolerance 2048) ≤ _
  apply odd_bound (m := m)
  apply (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ (r:ℂ) _) _).trans
  have hsub := (norm_sub_le_norm_sub_add_norm_sub (snap 2048 k)
    (polarMid 2048 Q q i) (r:ℂ))
  unfold tolerance
  push_cast at ha ⊢
  linarith only [hsub,ha,hdist,hz]

theorem row_six_block {q i : ℕ} (hl : 2008 ≤ q) (hu : q < 2088) (hi : i < 200) :
    let k := Fixed.rep 2048 (Fixed.location 4032 q i)
    Fixed.value 2048 k.1 k.2 ≤ 1/128 := by
  apply window (m := 0) (by decide) (by decide) (by omega) (by omega) (by omega) _ (by omega)
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 450 (show q+1 ≤ 2088 by omega))
    (show i+1 ≤ 200 by omega)) (by decide)

theorem row_eight_blocks {q i m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 23)
    (hl : 2048*(2*m+1) ≤ q+40) (hu : q < 2048*(2*m+1)+40)
    (hi : (2*m+1)*(i+1) ≤ 5100) :
    let k := Fixed.rep 2048 (Fixed.location 98304 q i)
    Fixed.value 2048 k.1 k.2 ≤ 1/128 := by
  have hi' : i+1 ≤ 5100 := by nlinarith [Nat.zero_le (m*i)]
  apply window (m := m) (by decide) (by decide) (by omega) hl hu _ (by omega)
  calc
    _ ≤ 450*(2062*(2*m+1))*(i+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 450 (by omega))
    _ = 450*2062*((2*m+1)*(i+1)) := by ring
    _ ≤ 450*2062*5100 := Nat.mul_le_mul_left _ hi
    _ ≤ _ := by decide

/-- Membership can be witnessed by any one sample, even when the
same integer entry is visited again on another circle. -/
def InWindow (k : ℤ × ℤ) : Prop :=
  (∃ q i, 2008 ≤ q ∧ q < 2088 ∧ i < 200 ∧ Fixed.rep 2048 (Fixed.location 4032 q i) = k) ∨
  (∃ q i m, 1 ≤ m ∧ m ≤ 23 ∧ 2048*(2*m+1) ≤ q+40 ∧ q < 2048*(2*m+1)+40 ∧
    (2*m+1)*(i+1) ≤ 5100 ∧ Fixed.rep 2048 (Fixed.location 98304 q i) = k)

theorem InWindow.bound {k} (h : InWindow k) : Fixed.value 2048 k.1 k.2 ≤ 1/128 := by
  rcases h with ⟨q,i,hl,hu,hi,rfl⟩|⟨q,i,m,hm,hm',hl,hu,hi,rfl⟩
  · exact row_six_block hl hu hi
  · exact row_eight_blocks hm hm' hl hu hi

/-- Only the representatives used by an integer sum need angular partitions. -/
def PartitionRow (L p Q m : ℕ) : Prop :=
  ∃ w : ℤ × ℤ → ℤ,
    (∀ k, Fixed.Wedge L k → Fixed.Used L p Q k →
      Cell (snap L k) (tolerance L) ((w k:ℝ)/10000000) ∨
        (L = 2048 ∧ InWindow k ∧ 78125 ≤ w k)) ∧
    Fixed.SumBounds L p Q m w

theorem PartitionRow.row {L p Q m : ℕ} (h : PartitionRow L p Q m) (hL : 2048 ≤ L) :
    Fixed.Row L p Q m := by
  obtain ⟨w,hw,hs⟩ := h
  refine ⟨w,?_,hs⟩
  intro k hk hu
  have hl : (2048:ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0:ℝ) < L := by linarith
  rcases hw k hk hu with hcell|⟨rfl,hk',hweight⟩
  · apply hcell.bound (wedge_size (by omega) hk)
    · unfold tolerance; positivity
    · unfold tolerance; rw [div_le_iff₀ (by positivity)]; linarith
  · exact hk'.bound.trans (by
      have hh : (78125:ℝ) ≤ w k := by exact_mod_cast hweight
      linarith)

def Partitions : Prop :=
  PartitionRow 16384 128 512 0 ∧
  PartitionRow 4096 128 256 84690 ∧
  PartitionRow 2048 128 4032 127923 ∧
  PartitionRow 8192 16128 16640 192696 ∧
  PartitionRow 2048 4160 98304 114672

theorem table_of_partitions (h : Partitions) : TableBounds := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact Fixed.table_of_checks ⟨a.row (by decide),b.row (by decide),c.row (by decide),
    d.row (by decide),e.row (by decide)⟩

end Inaba13.Area
