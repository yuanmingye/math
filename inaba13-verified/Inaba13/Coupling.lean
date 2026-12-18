import Inaba13.GroupLaw

/-! One uniform angle per block, with arbitrary dependence among angles.
Translations are independent of the angles and of one another. -/
noncomputable section
namespace Inaba13.Groups
open MeasureTheory Margin Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {s : Finset ℂ} (B : Finset (Finset ℂ)) {A : Type*} [MeasurableSpace A]

def successful (r : ℝ) (θ : B → A → ℝ) : Set (A × (B → Shift)) :=
  {u | ∀ i, (θ i u.1, u.2 i) ∈ pass i.val r}

variable {B} {μ : Measure A} [IsProbabilityMeasure μ] {θ : B → A → ℝ}

lemma coupled_lower (hθ : ∀ i, MeasurePreserving (θ i) μ uniform) {r : ℝ} (hr : radius ≤ r)
    (i : B) (hj : ∀ j ∈ univ.erase i, j.val.card ≤ 10)
    (hn : (∑ j ∈ univ.erase i, j.val.card) ≤ 13-i.val.card) :
    0.75 ^ (13 - i.val.card) * sample.real (pass i.val r) ≤
      (μ.prod (shifts B)).real (successful B r θ) :=
  Test.coupled_lower (fun s => pass s r) (fun s => pass_meas s r)
    (fun s t => ten s r t hr) hθ i hj hn

def Bounds (μ : Measure A) (B : Finset (Finset ℂ)) (θ : B → A → ℝ) : Prop :=
  0.0000000108 < (μ.prod (shifts B)).real (successful B 1 θ) ∧
  0.00000000768 < (μ.prod (shifts B)).real (successful B radius θ)

theorem coupled (est : Wide.Estimate) (plan : Plan s B) (hs : s.card ≤ 13)
    (hθ : ∀ i, MeasurePreserving (θ i) μ uniform) : Bounds μ B θ := by
  obtain ⟨i,hi,hj,hn⟩ := plan.main hs
  have hd := plan.small _ i.property
  let p := fun x : i.val => x.val
  have hp : ∀ x y, dist (p x) (p y) ≤ 48 := fun x y => hd _ x.property _ y.property
  have hm : Fintype.card i.val ≤ 13 := by rwa [Fintype.card_coe]
  constructor
  · refine lt_of_lt_of_le ?_ (coupled_lower hθ smaller.le i hj hn)
    apply allowance i.val 1 est hd hi smaller.le (by norm_num)
    rw [pass_one]
    exact (Joint.arbitrary est p hp hm).2
  · refine lt_of_lt_of_le ?_ (coupled_lower hθ le_rfl i hj hn)
    apply allowance i.val radius est hd hi le_rfl (by norm_num)
    rw [pass_margin]
    exact probability p est hp hm

theorem shared (est : Wide.Estimate) (plan : Plan s B) (hs : s.card ≤ 13) :
    Bounds uniform B (fun _ => id) :=
  coupled est plan hs (fun _ => MeasurePreserving.id uniform)

theorem independent (est : Wide.Estimate) (plan : Plan s B) (hs : s.card ≤ 13) :
    Bounds (Measure.pi (fun _ : B => uniform)) B (fun i => Function.eval i) :=
  coupled est plan hs (measurePreserving_eval (fun _ : B => uniform))

end Inaba13.Groups
