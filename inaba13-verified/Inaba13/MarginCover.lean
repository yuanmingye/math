import Inaba13.Drawing

/-! The experiment on a contracted input yields a positive clearance
after dilation. All claims here hold without a diameter assumption. -/
noncomputable section
namespace Inaba13.Margin
open MeasureTheory Finset Groups
open scoped Classical
set_option maxHeartbeats 1400000

def scale : ℝ := 1 + 1/20000000000
def contract (x : ℂ) := x / (scale:ℂ)
def shrink (s : Finset ℂ) := s.image contract
def expand (C : Finset ℂ) := C.image (fun c => (scale:ℂ)*c)

def Clear (s C : Finset ℂ) : Prop :=
  C.card ≤ s.card ∧
  (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000000 ≤ dist a b) ∧
  ∀ x ∈ s, ∃ c ∈ C, dist x c < 1-1/20000000000

theorem restore {s C : Finset ℂ} (hc : C.card ≤ (shrink s).card)
    (hd : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ dist a b)
    (hp : ∀ x ∈ shrink s, ∃ c ∈ C, dist x c < radius) :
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
    exact h.trans (by norm_num [scale,radius])

theorem sample_clear {s : Finset ℂ} {B : Finset (Finset ℂ)} (p : Plan (shrink s) B)
    {A : Type*} (θ : B → A → ℝ) (u : A × (B → Shift)) (h : u ∈ successful B radius θ) :
    Clear s (expand (centres p θ u)) := by
  obtain ⟨hc,hd,hp⟩ := realized p θ u smaller.le h
  exact restore hc hd hp

/-- A single common random rotation, or one independent rotation per block.
In both cases each block has an independent random translation. -/
theorem sampler (est : Wide.Estimate) (s : Finset ℂ) (hn : s.card ≤ 13) :
    ∃ B, ∃ p : Plan (shrink s) B, Bounds uniform B (fun _ => id) ∧
    Bounds (Measure.pi (fun _ : B => uniform)) B (fun i => Function.eval i) ∧
    ∀ u ∈ successful B radius (fun _ : B => @id ℝ),
      Clear s (expand (centres p (fun _ => id) u)) := by
  have hm : (shrink s).card ≤ 13 := card_image_le.trans hn
  obtain ⟨B,p⟩ := decompose (shrink s) hm
  exact ⟨B,p,shared est p hm,independent est p hm,sample_clear p _⟩

theorem separated (est : Wide.Estimate) (s : Finset ℂ) (hn : s.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ s.card ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2+1/10000000000 ≤ dist a b) ∧
      ∀ x ∈ s, ∃ c ∈ C, dist x c < 1-1/20000000000 := by
  obtain ⟨B,p,h,_,hf⟩ := sampler est s hn
  have he : (successful B radius (fun _ : B => @id ℝ)).Nonempty := by
    by_contra! h'
    have hh := h.2
    rw [h'] at hh
    norm_num [Measure.real] at hh
  obtain ⟨u,hu⟩ := he
  exact ⟨_,hf u hu⟩

end Inaba13.Margin
