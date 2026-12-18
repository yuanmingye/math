import Inaba13.Drawing
import Inaba13.RepairGroups

/-! For each accepted draw the corrected translations move by less than
0.027001.  Shrink the input first, and undo the shrinkage after drawing
the centres to secure uniform strict inequalities. -/
noncomputable section
namespace Inaba13.Repair
open MeasureTheory Joint Finset Groups
open scoped Classical
set_option maxHeartbeats 1400000

/-- A strict bound for use with the open-ball interface. -/
def limitRadius : ℝ := rho + 1/1000000000000000

def scale : ℝ := 1 + 1/20000000
def contract (x : ℂ) := x / (scale:ℂ)
def shrink (s : Finset ℂ) := s.image contract
def expand (C : Finset ℂ) := C.image (fun c => (scale:ℂ)*c)

def Clear (s C : Finset ℂ) : Prop :=
  C.card ≤ s.card ∧
  (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000 ≤ dist a b) ∧
  ∀ x ∈ s, ∃ c ∈ C, dist x c < 1-1/20000000

theorem restore {s C : Finset ℂ} (hc : C.card ≤ (shrink s).card)
    (hd : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ dist a b)
    (hp : ∀ x ∈ shrink s, ∃ c ∈ C, dist x c < limitRadius) :
    Clear s (expand C) := by
  have hs : 0 < scale := by norm_num [scale]
  have ds (a b : ℂ) : dist ((scale:ℂ)*a) ((scale:ℂ)*b) = scale * dist a b := by
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,dist_eq_norm]
  refine ⟨card_image_le.trans (hc.trans card_image_le),?_,?_⟩
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have h : x ≠ y := fun e => hab (by rw [e])
    rw [ds]
    exact le_trans (by norm_num [scale]) (mul_le_mul_of_nonneg_left (hd x hx y hy h) hs.le)
  · intro x hx
    obtain ⟨c,hc',hx'⟩ := hp (contract x) (mem_image_of_mem _ hx)
    refine ⟨(scale:ℂ)*c,mem_image_of_mem (fun c => (scale:ℂ)*c) hc',?_⟩
    have h := mul_lt_mul_of_pos_left hx' hs
    rw [← ds, show (scale:ℂ)*contract x = x from
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')] at h
    exact h.trans (by norm_num [scale,limitRadius,rho])

def delta (a b : Shift) := chart a.1 a.2 - chart b.1 b.2

def Corrected (s : Finset ℂ) (t : ℝ) (u v : Shift) : Prop :=
  ‖delta v u‖ < 0.027001 ∧ ∀ x ∈ s, gap (place (t,v) x) ≤ rho

lemma adjust (s : Finset ℂ) (t : ℝ) (u : Shift) (h : (t,u) ∈ attempt s) :
    ∃ v, Corrected s t u v := by
  obtain ⟨d,hd,hd'⟩ := move (fun i : s => place (t,u) i.val) h
  obtain ⟨a,b,he⟩ := chart_surj (chart u.1 u.2+d)
  refine ⟨(a,b),?_,fun x hx => ?_⟩
  · change ‖chart a b - chart u.1 u.2‖ < _
    rwa [he,add_sub_cancel_left]
  · change gap (rot t*x+chart a b) ≤ _
    rw [he,← add_assoc]
    exact hd' ⟨x,hx⟩

variable {s : Finset ℂ} {B : Finset (Finset ℂ)} {A : Type*} (p : Plan (shrink s) B)
    (θ : B → A → ℝ)

theorem clear_of_corrected (u : A × (B → Shift)) (v : B → Shift)
    (h : ∀ i, Corrected i.val (θ i u.1) (u.2 i) (v i)) :
    Clear s (expand (centres p θ (u.1,v))) := by
  have hh : (u.1,v) ∈ successful B limitRadius θ := by
    intro i x hx
    exact lt_of_le_of_lt ((h i).2 x hx) (by unfold limitRadius; linarith)
  obtain ⟨hc,hd,hp⟩ := realized p θ (u.1,v) (by norm_num [limitRadius,rho] : limitRadius ≤ 1) hh
  exact restore hc hd hp

theorem sample_clear (u : A × (B → Shift)) (h : u ∈ Test.allPass B attempt θ) :
    ∃ v : B → Shift, (∀ i, Corrected i.val (θ i u.1) (u.2 i) (v i)) ∧
      Clear s (expand (centres p θ (u.1,v))) := by
  choose v hv using fun i : B => adjust i.val (θ i u.1) (u.2 i) (h i)
  exact ⟨v,hv,clear_of_corrected p θ u v hv⟩

/-- A common random angle and independent random translations, with one
possible correction per block. This includes the empty set. -/
theorem sampler (est : Wide.Estimate) (s : Finset ℂ) (hn : s.card ≤ 13) :
    ∃ B, ∃ p : Plan (shrink s) B,
      0.0029574 < (uniform.prod (shifts B)).real (Test.allPass B attempt (fun _ => id)) ∧
      ∀ u ∈ Test.allPass B attempt (fun _ : B => @id ℝ), ∃ v : B → Shift,
        (∀ i, Corrected i.val u.1 (u.2 i) (v i)) ∧
        Clear s (expand (centres p (fun _ => id) (u.1,v))) := by
  have hm : (shrink s).card ≤ 13 := card_image_le.trans hn
  obtain ⟨B,p⟩ := decompose (shrink s) hm
  exact ⟨B,p,grouped est p hm (fun _ => MeasurePreserving.id uniform),
    sample_clear p (fun _ => id)⟩

theorem separated (est : Wide.Estimate) (s : Finset ℂ) (hn : s.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ s.card ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000 ≤ dist a b) ∧
      ∀ x ∈ s, ∃ c ∈ C, dist x c < 1-1/20000000 := by
  obtain ⟨B,p,h,hf⟩ := sampler est s hn
  have he : (Test.allPass B attempt (fun _ : B => @id ℝ)).Nonempty := by
    by_contra! h'
    rw [h'] at h
    norm_num [Measure.real] at h
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,_,hc⟩ := hf u hu
  exact ⟨_,hc⟩

end Inaba13.Repair
