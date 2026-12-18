import Inaba13.StrideLookup

noncomputable section
namespace Inaba13.Stride
open Inaba13.Fixed
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000


/-- x and y are in units of 1/32. The last annulus may extend beyond y. -/
structure Job where
  v : Block
  x : ℕ
  y : ℕ

def Job.Valid (a : Job) : Prop :=
  a.v.Fit ∧ 32*a.v.p ≤ a.x*a.v.L ∧ a.y*a.v.L ≤ 32*a.v.stop ∧
  20*(a.v.d+223) ≤ 128*a.v.L ∧
  (a.v.target ≤ 129000 ∨ (a.v.target ≤ 193000 ∧ 63 ≤ a.x ∧ a.y ≤ 65))

instance (a : Job) : Decidable a.Valid := by unfold Job.Valid; infer_instance

def plan : List Job :=
  [⟨⟨2048, 128, 3904, 0, 924, 98, 129000⟩, 2, 63⟩,
   ⟨⟨8192, 16128, 512, 0, 3812, 98, 193000⟩, 63, 65⟩,
   ⟨⟨2048, 4160, 1344, 1, 795, 260, 129000⟩, 65, 128⟩,
   ⟨⟨2048, 8192, 1366, 1, 1192, 260, 129000⟩, 128, 192⟩,
   ⟨⟨2048, 12288, 1366, 1, 1589, 260, 129000⟩, 192, 256⟩,
   ⟨⟨2048, 16384, 1639, 2, 1582, 415, 129000⟩, 256, 384⟩,
   ⟨⟨2048, 24576, 1171, 3, 1701, 555, 129000⟩, 384, 512⟩,
   ⟨⟨2048, 32768, 1171, 3, 2126, 555, 129000⟩, 512, 640⟩,
   ⟨⟨2048, 40960, 1171, 3, 2551, 555, 129000⟩, 640, 768⟩,
   ⟨⟨2048, 49152, 1171, 3, 2012, 660, 129000⟩, 768, 896⟩,
   ⟨⟨2048, 57344, 1171, 3, 2299, 660, 129000⟩, 896, 1024⟩,
   ⟨⟨2048, 65536, 1171, 3, 2587, 660, 129000⟩, 1024, 1152⟩,
   ⟨⟨2048, 73728, 1171, 3, 2874, 660, 129000⟩, 1152, 1280⟩,
   ⟨⟨2048, 81920, 1171, 3, 3161, 660, 129000⟩, 1280, 1408⟩,
   ⟨⟨2048, 90112, 1171, 3, 3449, 660, 129000⟩, 1408, 1536⟩]

def test (l : List Job) : ℕ × Bool :=
  l.foldr (fun a z => (a.x,decide (a.Valid ∧ a.y = z.1) && z.2)) (1536,true)

theorem connected : test plan = (2,true) := by decide +kernel

def lookups (l : List Job) := (l.map fun a => a.v.n*(2*a.v.K)).sum

theorem size : lookups plan = 79342448 := by decide +kernel

theorem old_size :
    2*512*(512-128) + 2*256*(256-128) + 2*4032*(4032-128) +
      2*16640*(16640-16128) + 2*98304*(98304-4160) = (18558443520:ℕ) := by decide +kernel

lemma Job.small {a : Job} (h : a.Valid) : a.v.tol ≤ 1/20 := by
  have hl : (0:ℝ) < a.v.L := by exact_mod_cast h.1.1
  have hh : 20*((a.v.d:ℝ)+223) ≤ 128*a.v.L := by exact_mod_cast h.2.2.2.1
  unfold Block.tol
  field_simp
  linarith

lemma Job.bound {a : Job} (h : a.Valid) (hs : a.v.Sums)
    {r : ℝ} (hx : (a.x:ℝ)/32 ≤ r) (hy : r ≤ (a.y:ℝ)/32) :
    circleCorrection r ≤ ceilingPair r := by
  obtain ⟨hv,ha,hb,_,ht⟩ := h
  have hl : (0:ℝ) < a.v.L := by exact_mod_cast hv.1
  have h₁ : (a.v.p:ℝ)/a.v.L ≤ a.x/32 := by
    rw [div_le_div_iff₀ hl (by norm_num),mul_comm _ (32:ℝ)]
    exact_mod_cast ha
  have h₂ : (a.y:ℝ)/32 ≤ a.v.stop/a.v.L := by
    rw [div_le_div_iff₀ (by norm_num) hl,mul_comm _ (32:ℝ)]
    exact_mod_cast hb
  apply (Block.upper hv hs (h₁.trans hx) (hy.trans h₂)).trans
  rcases ht with h|⟨h,h₃,h₄⟩
  · have hh : (a.v.target:ℝ) ≤ 129000 := by exact_mod_cast h
    unfold ceilingPair
    split <;> linarith
  · have hh : (a.v.target:ℝ) ≤ 193000 := by exact_mod_cast h
    have h₅ : (63:ℝ) ≤ a.x := by exact_mod_cast h₃
    have h₆ : (a.y:ℝ) ≤ 65 := by exact_mod_cast h₄
    rw [ceilingPair,if_pos (show critical r from ⟨by linarith,by linarith⟩)]
    linarith

lemma chain (l : List Job) (h : (test l).2 = true)
    (hs : ∀ a ∈ l, a.Valid → a.v.Sums)
    {r : ℝ} (hr : ((test l).1:ℝ)/32 < r) (hu : r ≤ 48) :
    circleCorrection r ≤ ceilingPair r := by
  induction l with
  | nil =>
    change (1536:ℝ)/32 < r at hr
    -- The empty suffix only occurs when the last endpoint has already been used.
    linarith
  | cons a l ih =>
    change (decide (a.Valid ∧ a.y = (test l).1) && (test l).2) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨ha,he⟩,hh⟩ := h
    rcases le_or_gt r ((a.y:ℝ)/32) with h|h
    · exact Job.bound ha (hs a (by simp) ha) hr.le h
    rw [he] at h
    exact ih hh (fun b hb => hs b (List.mem_cons_of_mem _ hb)) h

/-- All remaining numerical conditions. There is no assumption in these
definitions about the first five intervals of the older grid. -/
def Remaining : Prop := ∀ a ∈ plan, a.v.Sums
def Tables : Prop := ∀ a ∈ plan, a.v.Checked
def Partitions : Prop := ∀ a ∈ plan, a.v.Partitions

theorem from_valid (h : ∀ a ∈ plan, a.Valid → a.v.Sums) {r : ℝ}
    (hr : 1/16 < r) (hu : r ≤ 48) : circleCorrection r ≤ ceilingPair r :=
  chain plan (by rw [connected]) h (by rw [connected]; norm_num; linarith) hu

end Inaba13.Stride
