import Inaba13.ConeRow

noncomputable section
namespace Inaba13.Cone
open Inaba13.Short Inaba13.Area
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000


def model (j i : ℝ) : ℂ := -⟨j/16384, Real.sqrt 3*j*i/16384^2⟩

lemma model_radius (j i : ℝ) : J (model j i) = j^2*(16384^2+3*i^2) := by
  unfold J model
  rw [norm_neg,ns]
  dsimp
  linear_combination (j^2*i^2)*rt

def fee (c n : ℂ) := ∫ t in Set.Icc (-1:ℝ) 1, slice n c eps t

lemma pass_bound {v : Box} {j i : ℝ} {p q r s : ℤ} {n : ℂ} {z : Pass}
    (hv : InBox v j i) (ha : 1 ≤ v.a) (hl : 0 ≤ v.l)
    (hc : 1/128 ≤ ‖model j i‖) (hd : ‖model j i‖ ≤ 1/16)
    (hn : Axis n) (h : good v p q r s z = true)
    (hxy : ∀ d ∈ Set.Icc (0:ℝ) 1, i = mix d v.l v.h →
      X (localC n (model j i)) = j*mix d p r ∧
      Y (localC n (model j i)) = j*mix d q s) :
    fee (model j i) n ≤ (z.z:ℝ)/(16384*1000000) := by
  have he : J (localC n (model j i)) = j^2*(16384^2+3*i^2) := by
    rw [← model_radius,J,J,local_norm hn]
  have hf := frame hv ha hl (by rwa [local_norm hn]) he hxy
  unfold fee
  simp_rw [rotate_slice hn]
  exact row_sound hf (by rwa [local_norm hn]) h

lemma axes_total (c : ℂ) :
    total c eps = fee c A + (fee c B + (fee c C + (fee c (-A) + (fee c (-B) + fee c (-C))))) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  unfold total axes fee
  rw [sum_insert,sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton] <;>
    norm_num [A,B,C,Complex.ext_iff] <;> try linarith

def ValidBox (v : Box) : Prop :=
  ∀ j i, InBox v j i → 1/128 ≤ ‖model j i‖ → ‖model j i‖ ≤ 1/16 →
    envelopeMean (model j i) eps ≤ 0.0129

set_option maxHeartbeats 3000000 in
theorem box_bound {v : Box} {a b c d e f : Pass} (h : check v a b c d e f = true) :
    ValidBox v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hl,hz⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := h
  intro j i hv hc hd
  have h0 := pass_bound hv ha hl hc hd (n := A) (by simp [Axis]) e0 (by
    intro d _ he
    rw [he]
    constructor <;> simp only [X,Y,localC,U,V,model,A,Complex.neg_re,Complex.neg_im,D,mix] <;>
      push_cast <;> field_simp <;> ring_nf)
  have h1 := pass_bound hv ha hl hc hd (n := B) (by simp [Axis]) e1 (by
    intro d _ he
    rw [he]
    constructor <;> simp only [X,Y,localC,U,V,model,B,Complex.neg_re,Complex.neg_im,D,mix] <;>
      push_cast <;> field_simp <;> ring_nf
    rw [rt]
    ring)
  have h2 := pass_bound hv ha hl hc hd (n := C) (by simp [Axis]) e2 (by
    intro d _ he
    rw [he]
    constructor <;> simp only [X,Y,localC,U,V,model,C,Complex.neg_re,Complex.neg_im,D,mix] <;>
      push_cast <;> field_simp <;> ring_nf
    rw [rt]
    ring)
  have h3 := pass_bound hv ha hl hc hd (n := (-A)) (by simp [Axis]) e3 (by
    intro d _ he
    rw [he]
    constructor <;> simp only [X,Y,localC,U,V,model,A,Complex.neg_re,Complex.neg_im,D,mix] <;>
      push_cast <;> field_simp <;> ring_nf)
  have h4 := pass_bound hv ha hl hc hd (n := (-B)) (by simp [Axis]) e4 (by
    intro d _ he
    rw [he]
    constructor <;> simp only [X,Y,localC,U,V,model,B,Complex.neg_re,Complex.neg_im,D,mix] <;>
      push_cast <;> field_simp <;> ring_nf
    rw [rt]
    ring)
  have h5 := pass_bound hv ha hl hc hd (n := (-C)) (by simp [Axis]) e5 (by
    intro d _ he
    rw [he]
    constructor <;> simp only [X,Y,localC,U,V,model,C,Complex.neg_re,Complex.neg_im,D,mix] <;>
      push_cast <;> field_simp <;> ring_nf
    rw [rt]
    ring)
  have ht := mean_upper (model j i) eps
  rw [axes_total] at ht
  have hsum : (a.z:ℝ)+b.z+c.z+d.z+e.z+f.z ≤ 6*16384*1012900 := by
    unfold D at hz; exact_mod_cast hz
  linarith only [ht,h0,h1,h2,h3,h4,h5,hsum]

end Inaba13.Cone
