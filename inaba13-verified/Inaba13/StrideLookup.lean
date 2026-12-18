import Inaba13.Partition
import Inaba13.StrideSector

noncomputable section
namespace Inaba13.Stride
open Inaba13.Fixed
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000

namespace Block

variable {v : Block}

lemma slack (hv : v.Fit) {c : ℂ} {k : ℤ × ℤ} (h : Snaps v.L c k) :
    ‖c-snap v.L k‖ + v.width ≤ v.tol := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h
  have hl : 0 < (v.L:ℝ) := by exact_mod_cast hv.1
  have aux (x y : ℝ) (hs : |x*v.L-y| ≤ 0.501) : |x-y/v.L| ≤ 0.501/(v.L:ℝ) := by
    rw [show x-y/v.L = (x*v.L-y)/v.L by field_simp,abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right hs hl.le
  have he : chart a b - snap v.L k = chart (a-k.1/(v.L:ℝ)) (b-k.2/(v.L:ℝ)) := by
    rw [sub_eq_iff_eq_add]
    unfold snap
    rw [← chart_add,sub_add_cancel,sub_add_cancel]
  rw [he]
  apply (add_le_add_right (grid_error (aux _ _ ha) (aux _ _ hb)) (v.width)).trans
  unfold width tol
  field_simp
  linarith


def key (v : Block) (i k : ℕ) := rep v.L (location v.K (v.index i) k)
def Used (v : Block) (w : ℤ × ℤ) :=
  ∃ i < v.n, ∃ k < 2*v.K, v.key i k = w

def Mass (v : Block) (w : ℤ × ℤ → ℤ) :=
  ∀ i < v.n, ∑ k ∈ range (2*v.K), w (v.key i k) ≤ 2*(v.K:ℤ)*v.target

def Entry (v : Block) (w : ℤ × ℤ → ℤ) :=
  ∀ x : ℤ × ℤ, Wedge v.L x → v.Used x →
    envelopeMean (snap v.L x) v.tol ≤ (w x:ℝ)/10000000

def Checked (v : Block) := ∃ w, v.Entry w ∧ v.Mass w

lemma key_value (x : ℤ × ℤ) :
    envelopeMean (snap v.L x) v.tol = value v.tol v.L x.1 x.2 := by
  cases x; rfl

lemma checked_sums (hv : v.Fit) (h : v.Checked) : v.Sums := by
  obtain ⟨w,hw,hs⟩ := h
  intro i hi
  calc
    sectorSum v.width v.L v.K (v.index i) ≤
        ∑ k ∈ range (2*v.K), (w (v.key i k):ℝ)/10000000 := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      have h₁ := sample_snaps hv.1 (lt_of_lt_of_le (index_lt hi) hv.2.2.2.1) hk'
      have h₂ := slack hv h₁
      have hh := integral_mono (envelope_integrable _ _) (envelope_integrable _ _)
        (fun _ => envelope_mono h₂)
      apply le_trans hh
      obtain ⟨ha,he⟩ := Stride.rep_ok v.tol hv.1 (location v.K (v.index i) k)
      have hb := hw _ ha ⟨i,hi,k,hk',rfl⟩
      rw [key_value] at hb
      have hmid := he.ge.trans hb
      rw [← key_value] at hmid
      exact hmid
    _ ≤ 2*(v.K:ℝ)*((v.target:ℝ)/10000000) := by
      rw [← Finset.sum_div,← Int.cast_sum,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast hs i hi

/-- The two independent proof obligations for a block. -/
def Partitions (v : Block) := ∃ w, v.Mass w ∧
  (∀ x, Wedge v.L x → v.Used x → Area.Cell (snap v.L x) v.tol ((w x:ℝ)/10000000))

lemma tol_pos (hv : v.Fit) : 0 < v.tol := by
  have := hv.1
  unfold tol
  positivity

lemma partitions_checked (hv : v.Fit) (hd : v.tol ≤ 1/20) (hc : v.Partitions) : v.Checked := by
  obtain ⟨w,hw,h⟩ := hc
  exact ⟨w,fun x hx hu => (h x hx hu).bound (Area.wedge_size hv.1 hx) (tol_pos hv) hd,hw⟩

end Block
end Inaba13.Stride
