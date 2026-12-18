import Inaba13.StrideMass
import Inaba13.ConeBound

namespace Inaba13.Reflect
open Inaba13.Short Inaba13.Area Inaba13.Cone
open MeasureTheory Finset

set_option maxHeartbeats 1200000


/-- (x, √3 y), so all line and squared distance operations are rational. -/
structure Pt where
  x : ℚ
  y : ℚ

namespace Pt
noncomputable def val (z : Pt) : ℂ := ⟨z.x,Real.sqrt 3*z.y⟩
def sq (z : Pt) := z.x^2+3*z.y^2
def lin (z : Pt) (t : ℚ) := 2*(z.x+z.y*t)
def diff (c : Pt) (k : ℤ × ℤ) : Pt :=
  ⟨2*(k.1:ℚ)+k.2-c.x,(k.2:ℚ)-c.y⟩
def localPt (n c : Pt) : Pt := ⟨n.x*c.x+3*n.y*c.y,n.x*c.y-n.y*c.x⟩

lemma sq_val (c : Pt) : (c.sq:ℝ) = ‖c.val‖^2 := by
  rw [ns]
  simp only [sq,val,mul_pow,rt]
  push_cast
  ring

lemma diff_val (c : Pt) (k : ℤ × ℤ) : (c.diff k).val = lat k - c.val := by
  apply Complex.ext <;> simp [val,diff,lat,chart]
  ring

lemma lin_val (z : Pt) (t : ℚ) : (z.lin t:ℝ) = line A z.val t := by
  simp [lin,line,A,U,V,val]

lemma local_val (n c : Pt) : (n.localPt c).val = localC n.val c.val := by
  apply Complex.ext <;> simp [val,localPt,localC,U,V]
  · linear_combination -((n.y:ℝ)*c.y)*rt
  · ring

end Pt

def testQ (a b p q k h : ℚ) : Prop :=
  let u := k*q^2-h/3
  let v := k*p*q
  let w := k*p^2-h
  0 ≤ u*a^2+2*v*a+w ∧ 0 ≤ u*b^2+2*v*b+w ∧
    (u ≤ 0 ∨ 0 ≤ u*a+v ∨ u*b+v ≤ 0 ∨ v^2 ≤ u*w)

instance (a b p q k h) : Decidable (testQ a b p q k h) := by
  unfold testQ; dsimp only; infer_instance

lemma testQ_cast {a b p q k h : ℚ} (hv : testQ a b p q k h) :
    checkSq a b p q k h := by
  unfold testQ at hv
  dsimp only at hv
  unfold checkSq nonnegative quad
  exact_mod_cast hv

def avoid (z : Pt) (e a b : ℚ) : Prop :=
  0 ≤ z.lin a ∧ 0 ≤ z.lin b ∧ testQ a b (2*z.x) (2*z.y) 1 ((z.sq+2*e)^2)

instance (z e a b) : Decidable (avoid z e a b) := by unfold avoid; infer_instance

lemma avoid_cast {z : Pt} {e a b : ℚ} (h : avoid z e a b) : skip A z.val e a b := by
  obtain ⟨ha,hb,hh⟩ := h
  refine ⟨by rw [← Pt.lin_val]; exact_mod_cast ha,by rw [← Pt.lin_val]; exact_mod_cast hb,?_⟩
  have h₁ := testQ_cast hh
  have hx : 2*U A z.val = ((2*z.x:ℚ):ℝ) := by simp [A,U,Pt.val]
  have hy : 2*V A z.val / Real.sqrt 3 = ((2*z.y:ℚ):ℝ) := by
    simp [A,V,Pt.val]; field_simp
  rw [hx,hy,← Pt.sq_val]
  push_cast at h₁ ⊢
  exact h₁

def allow (z : Pt) (e a b p q : ℚ) : Prop :=
  let d := z.sq-12/5*e
  25/4 < z.sq ∨ (z.lin a ≤ -4*e ∧ z.lin b ≤ -4*e) ∨
    (0 ≤ d ∧ z.lin a ≤ (p+q*a)*d ∧ z.lin b ≤ (p+q*b)*d)

instance (z e a b p q) : Decidable (allow z e a b p q) := by
  unfold allow; dsimp only; infer_instance

def safeList (c : Pt) (e a b p q : ℚ) :=
  ∀ k ∈ (Icc (-2:ℤ) 2) ×ˢ (Icc (-2:ℤ) 2), allow (c.diff k) e a b p q
instance (c e a b p q) : Decidable (safeList c e a b p q) := by
  unfold safeList; infer_instance

lemma safe_cast {c : Pt} {e a b p q : ℚ} (h : safeList c e a b p q) :
    below A c.val e a b p q := by
  intro k hk
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  have hh := h k hk
  have hb' : ¬ (25:ℚ)/4 < (c.diff k).sq := by
    intro ht
    have ht' : ((25/4:ℚ):ℝ) < ((c.diff k).sq:ℝ) := by exact_mod_cast ht
    rw [Pt.sq_val,Pt.diff_val] at ht'
    norm_num at ht'
    nlinarith [norm_nonneg (lat k-c.val)]
  have he := Or.resolve_left hh hb'
  dsimp only
  unfold denom affine
  rw [← Pt.diff_val,← Pt.sq_val,← Pt.lin_val,← Pt.lin_val]
  rw [show (12:ℝ)/5 = ((12/5:ℚ):ℝ) by norm_num]
  exact_mod_cast he

end Inaba13.Reflect
