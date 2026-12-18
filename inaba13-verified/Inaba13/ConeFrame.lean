import Inaba13.ConeRates

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000


def X (c : ℂ) := -2*16384^2*c.re
def Y (c : ℂ) := -2*16384^2*(c.im/Real.sqrt 3)
def J (c : ℂ) := 16384^4*‖c‖^2
def proj (c : ℂ) (t : ℝ) := 16384^2 * (X c + Y c*t)

structure Frame (u : Profile) (c : ℂ) (j : ℝ) : Prop where
  size : ‖c‖ ≤ 1/16
  pos : 1 ≤ j
  x : (u.x:ℝ) ≤ X c
  xmax : X c ≤ (u.xmax:ℝ)
  y : (u.y:ℝ) ≤ Y c
  z : Y c ≤ (u.z:ℝ)
  lo : j*u.lo ≤ J c - 3*16384
  hi : J c + 2*16384 ≤ j*u.hi
  low : (u.low:ℝ) ≤ J c - 3*16384
  high : J c + 2*16384 ≤ (u.high:ℝ)
  cent : ∀ {a b : ℤ} {t : ℝ}, t ∈ Set.Icc (tval a) (tval b) →
    proj c t ∈ Set.Icc (j*outside u a b) (j*inside u a b)

def mix (d x y : ℝ) := (1-d)*x+d*y

lemma mix_between {d x y l h : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc l h) (hy : y ∈ Set.Icc l h) :
    mix d x y ∈ Set.Icc l h := by
  unfold mix
  constructor
  · nlinarith [hd.1,hd.2,hx.1,hy.1]
  · nlinarith [hd.1,hd.2,hx.2,hy.2]

lemma as_mix {a b t : ℝ} (h : t ∈ Set.Icc a b) :
    ∃ d ∈ Set.Icc (0:ℝ) 1, t = mix d a b := by
  rcases h.1.trans h.2 |>.eq_or_lt with he|he
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    simp only [mix,zero_mul,sub_zero,one_mul,add_zero]
    linarith [h.1,h.2]
  · have hp : 0 < b-a := by linarith
    refine ⟨(t-a)/(b-a),⟨div_nonneg (by linarith [h.1]) hp.le,
      (div_le_one hp).mpr (by linarith [h.2])⟩,?_⟩
    unfold mix
    field_simp
    ring

lemma corner_lower {a b p r : ℤ} {j d : ℝ} (hj : j ∈ Set.Icc (a:ℝ) b)
    (hd : d ∈ Set.Icc (0:ℝ) 1) : (corner a b p r:ℝ) ≤ j * mix d p r := by
  obtain ⟨e,he,rfl⟩ := as_mix hj
  have lower {l x y : ℝ} (d) (hd : d ∈ Set.Icc (0:ℝ) 1)
      (hx : l ≤ x) (hy : l ≤ y) : l ≤ mix d x y := by
    unfold mix; nlinarith [hd.1,hd.2]
  rw [show mix e a b * mix d p r =
        mix e (mix d ((a:ℝ)*p) (a*r)) (mix d ((b:ℝ)*p) (b*r)) by unfold mix; ring]
  unfold corner
  push_cast
  refine lower e he (lower d hd ?_ ?_) (lower d hd ?_ ?_) <;> simp

lemma rect {a b p q r s : ℝ} {d t : ℝ}
    (hd : d ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc a b) :
    mix d p r + mix d q s * t ∈
    Set.Icc (min (min (p+q*a) (p+q*b)) (min (r+s*a) (r+s*b)))
            (max (max (p+q*a) (p+q*b)) (max (r+s*a) (r+s*b))) := by
  obtain ⟨e,he,rfl⟩ := as_mix ht
  rw [show mix d p r + mix d q s * mix e a b =
    mix d (mix e (p+q*a) (p+q*b)) (mix e (r+s*a) (r+s*b)) by unfold mix; ring]
  refine mix_between hd (mix_between he ?_ ?_) (mix_between he ?_ ?_) <;> simp

structure InBox (v : Box) (j i : ℝ) : Prop where
  j : j ∈ Set.Icc (v.a:ℝ) v.b
  i : i ∈ Set.Icc (v.l:ℝ) v.h

theorem frame {v : Box} {c : ℂ} {j i : ℝ} {p q r s : ℤ}
    (hv : InBox v j i) (ha : 1 ≤ v.a) (hl : 0 ≤ v.l)
    (hc : ‖c‖ ≤ 1/16) (hr : J c = j^2*(16384^2+3*i^2))
    (hxy : ∀ d ∈ Set.Icc (0:ℝ) 1, i = mix d v.l v.h →
      X c = j*mix d p r ∧ Y c = j*mix d q s) :
    Frame (make v p q r s) c j := by
  obtain ⟨d,hd,hi⟩ := as_mix hv.i
  obtain ⟨hx,hy⟩ := hxy d hd hi
  have h₁ : (1:ℝ) ≤ v.a := by exact_mod_cast ha
  have h₂ : (0:ℝ) ≤ v.l := by exact_mod_cast hl
  have hj := h₁.trans hv.j.1
  have hj' : 0 ≤ j := by linarith
  have hi' := h₂.trans hv.i.1
  have hjl := hv.j.1
  have hjr := hv.j.2
  have hjb := hj'.trans hjr
  have hil := hv.i.1
  have hir := hv.i.2
  have lb : (v.a:ℝ)*(16384^2+3*(v.l:ℝ)^2) ≤ j*(16384^2+3*i^2) := by gcongr
  have ub : j*(16384^2+3*i^2) ≤ (v.b:ℝ)*(16384^2+3*(v.h:ℝ)^2) := by gcongr
  refine ⟨hc,hj,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hx]; exact corner_lower hv.j hd
  · have hh := corner_lower (p := -p) (r := -r) hv.j hd
    rw [hx]
    simp only [make,Int.cast_neg,mix] at hh ⊢
    linarith only [hh]
  · rw [hy]; exact corner_lower hv.j hd
  · have hh := corner_lower (p := -q) (r := -s) hv.j hd
    rw [hy]
    simp only [make,Int.cast_neg,mix] at hh ⊢
    linarith only [hh]
  · simp only [make,D,hr]; push_cast
    linarith only [mul_le_mul_of_nonneg_left lb hj',hj]
  · simp only [make,D,hr]; push_cast
    linarith only [mul_le_mul_of_nonneg_left ub hj',hj]
  · simp only [make,D,hr]; push_cast
    gcongr <;> norm_num
  · simp only [make,D,hr]; push_cast
    gcongr <;> norm_num
  · intro a b t ht
    have ht' := t_range ht
    have hh := rect (p := (p:ℝ)*16384) (q := q) (r := (r:ℝ)*16384) (s := s)
        hd (show 16384*t ∈ Set.Icc (a:ℝ) b from ht')
    simp only [proj,hx,hy,outside,inside,make,D,Set.mem_Icc]
    push_cast
    unfold mix at hh ⊢
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hh.1 hj']
    · linarith only [mul_le_mul_of_nonneg_left hh.2 hj']

end Inaba13.Cone
