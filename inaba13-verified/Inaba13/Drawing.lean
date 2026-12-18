import Inaba13.Coupling

/-! The centres returned by a successful sample. Each input is assigned to
the inverse image of a nearest lattice vertex in its own block. The theorem
also checks the inter-block distances after unused coins are discarded. -/
noncomputable section
namespace Inaba13.Groups
open MeasureTheory Margin Finset
open scoped Classical
set_option maxHeartbeats 1300000

def closest (z : ℂ) := Classical.choose (nearest z)
def back (u : Ω) (x : ℂ) := (lat (closest (place u x)) - chart u.2.1 u.2.2) / rot u.1

lemma back_dist (u : Ω) (x : ℂ) : dist x (back u x) = gap (place u x) := by
  have hz := rot_norm u.1
  have hn : rot u.1 ≠ 0 := by intro h; simp [h] at hz
  have hk : gap (place u x) = ‖place u x - lat (closest (place u x))‖ :=
    Classical.choose_spec (nearest _)
  rw [dist_eq_norm,show x-back u x = (place u x - lat (closest (place u x)))/rot u.1 by
    unfold back place; field_simp; ring, norm_div,hz,div_one,hk]

lemma back_sep (u : Ω) (x y : ℂ) (h : back u x ≠ back u y) :
    2 ≤ dist (back u x) (back u y) := by
  have hk : closest (place u x) ≠ closest (place u y) := by
    intro he; apply h; simp [back,he]
  unfold back
  rw [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,rot_norm,div_one,← dist_eq_norm]
  exact lat_separated hk

variable {s : Finset ℂ} {B : Finset (Finset ℂ)} (p : Plan s B) {A : Type*}
    (θ : B → A → ℝ) (u : A × (B → Shift))

lemma Plan.block (p : Plan s B) (x : s) : ∃ i : B, x.val ∈ i.val := by
  obtain ⟨b,hb,hx⟩ := (p.covers x.val).mp x.property
  exact ⟨⟨b,hb⟩,hx⟩

def Plan.home (p : Plan s B) (x : s) : B :=
  Classical.choose (p.block x)

lemma Plan.mem_home (p : Plan s B) (x : s) : x.val ∈ (p.home x).val :=
  Classical.choose_spec (p.block x)

lemma Plan.home_eq (p : Plan s B) (x : s) (i : B) (hx : x.val ∈ i.val) : p.home x = i := by
  by_contra h
  have hh := p.apart _ (p.home x).property _ i.property (fun he => h (Subtype.ext he))
    _ (p.mem_home x) _ hx
  rw [dist_self] at hh
  linarith

def coin (p : Plan s B) (θ : B → A → ℝ) (u : A × (B → Shift)) (x : s) : ℂ :=
  back (θ (p.home x) u.1,u.2 (p.home x)) x.val

def centres (p : Plan s B) (θ : B → A → ℝ) (u : A × (B → Shift)) : Finset ℂ :=
  univ.image (coin p θ u)

theorem assigned_iff {r : ℝ} :
    u ∈ successful B r θ ↔ ∀ x : s, dist x.val (coin p θ u x) < r := by
  simp only [coin,back_dist]
  constructor
  · exact fun h x => h _ _ (p.mem_home x)
  · intro h i x hx
    let y : s := ⟨x,p.within i.property hx⟩
    have he := h y
    rw [p.home_eq y i hx] at he
    exact he

theorem separated {r : ℝ} (hr : r ≤ 1) (h : u ∈ successful B r θ)
    (x y : s) (hne : coin p θ u x ≠ coin p θ u y) :
    2 ≤ dist (coin p θ u x) (coin p θ u y) := by
  by_cases he : p.home x = p.home y
  · unfold coin at hne ⊢
    rw [he] at hne ⊢
    exact back_sep _ _ _ hne
  have hd := p.apart _ (p.home x).property _ (p.home y).property
    (fun hh => he (Subtype.ext hh)) _ (p.mem_home x) _ (p.mem_home y)
  have hm := (assigned_iff p θ u).mp h
  have hy := hm y
  rw [dist_comm] at hy
  linarith [hm x,dist_triangle4 x.val (coin p θ u x) (coin p θ u y) y.val]

theorem realized {r : ℝ} (hr : r ≤ 1) (h : u ∈ successful B r θ) :
    let C := centres p θ u
    C.card ≤ s.card ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ dist a b) ∧
      ∀ x ∈ s, ∃ c ∈ C, dist x c < r := by
  refine ⟨card_image_le.trans (by simp),?_,?_⟩
  · intro a ha b hb hab
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact separated p θ u hr h x y hab
  · intro x hx
    let y : s := ⟨x,hx⟩
    exact ⟨coin p θ u y,mem_image_of_mem _ (mem_univ y),(assigned_iff p θ u).mp h y⟩

end Inaba13.Groups
