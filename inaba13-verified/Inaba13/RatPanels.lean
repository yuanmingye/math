import Inaba13.RatGeometry

namespace Inaba13.Reflect
open Inaba13.Short Inaba13.Area Inaba13.Cone
open MeasureTheory Finset

set_option maxHeartbeats 1200000


def primitive (t : ℚ) :=
  ∑ j ∈ range 30, (-1/3:ℚ)^j * (t^(2*j+1) / (((2*j:ℕ):ℚ) + 1))

lemma prim_cast (t : ℚ) : (primitive t:ℝ) = approxG t := by
  unfold primitive approxG
  push_cast
  rfl

def cost (p q d e f a b : ℚ) :=
  (b-a)*d + e*(primitive b - primitive a) + |e| *((1/3:ℚ)^30*(b-a)) +
    f*((b-a)/((p+q*a)*(p+q*b)))

lemma cost_cast (p q d e f a b : ℚ) :
    (cost p q d e f a b:ℝ) = panelBound p q d e f a b := by
  unfold cost panelBound affine
  push_cast
  rw [prim_cast,prim_cast]

def capA (k : Bool) : ℚ := if k then 1 else 0
def capB (k : Bool) : ℚ := if k then 0 else 79/75

lemma cap_ok (k : Bool) : capChoice (capA k) (capB k) := by
  cases k <;> norm_num [capChoice,capA,capB]

def goodFactor (a b p q r : ℚ) :=
  (r = 6 ∧ testQ a b p q (79/75) 1) ∨ (r = 1/2 ∧ testQ a b p q (-(79/75)) (-1))

instance (a b p q r) : Decidable (goodFactor a b p q r) := by unfold goodFactor; infer_instance

lemma factor_cast {a b p q r : ℚ} (h : goodFactor a b p q r) : factor a b p q r := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · left; exact ⟨by norm_num,by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using testQ_cast h⟩
  · right; exact ⟨by norm_num,by simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using testQ_cast h⟩

inductive Method where
  | middle
  | exclude (i j : ℤ)
  | basic (k : Bool)
  | direct (k : Bool) (p q r : ℚ)

structure Sheet where
  b : ℚ
  method : Method
  w : ℚ

def localTest (c : Pt) (e a b w : ℚ) (op : Method) : Bool :=
  match op with
  | .middle => decide (a = -1/8 ∧ b = 1/8 ∧ 17/128 ≤ w)
  | .exclude i j => decide (avoid (c.diff (i,j)) e a b ∧ (b-a)/2 ≤ w)
  | .basic k => decide (cost 1 0 (1/2+6*capA k) (6*capB k-6) 0 a b ≤ w)
  | .direct k p q r =>
      decide (1 ≤ p+q*a ∧ 1 ≤ p+q*b ∧ goodFactor a b p q r ∧
        safeList c e a b p q ∧ cost p q (1/2+r*capA k) (r*capB k) (-r) a b ≤ w)

lemma local_sound {c : Pt} {e a b w : ℚ} {op : Method}
    (h : localTest c e a b w op = true) : Parts A c.val e a b w := by
  cases op <;> simp only [localTest,decide_eq_true_eq] at h
  case middle =>
    obtain ⟨rfl,rfl,h⟩ := h
    have hh := Rat.cast_le (K := ℝ) |>.mpr h
    push_cast at hh ⊢
    exact Parts.middle.relax hh
  case exclude i j =>
    have hs := avoid_cast h.1
    rw [Pt.diff_val] at hs
    have hh := Rat.cast_le (K := ℝ) |>.mpr h.2
    push_cast at hh
    exact (Parts.exclude hs).relax hh
  case basic k =>
    have hh := Rat.cast_le (K := ℝ) |>.mpr h
    rw [cost_cast] at hh
    push_cast at hh
    exact (Parts.basic (cap_ok k)).relax hh
  case direct k p q r =>
    obtain ⟨ha,hb,hf,hs,hw⟩ := h
    have hh := Rat.cast_le (K := ℝ) |>.mpr hw
    rw [cost_cast] at hh
    push_cast at hh
    exact (Parts.direct (cap_ok k) (by unfold affine; exact_mod_cast ha)
      (by unfold affine; exact_mod_cast hb) (factor_cast hf) (safe_cast hs)).relax hh

def testRow (c : Pt) (e : ℚ) (l : List Sheet) (a s : ℚ) : Bool :=
  l.foldr (fun p f a s =>
    (decide (a ≤ p.b ∧ p.b ≤ 1) && localTest c e a p.b p.w p.method) &&
      f p.b (s-p.w)) (fun a s => decide (a = 1 ∧ 0 ≤ s)) a s

lemma row_parts {c : Pt} {e a s : ℚ} {l : List Sheet} (h : testRow c e l a s = true) :
    Parts A c.val e a 1 s := by
  induction l generalizing a s with
  | nil =>
    simp only [testRow,List.foldr_nil,decide_eq_true_eq] at h
    obtain ⟨rfl,hs⟩ := h
    rw [Rat.cast_one]
    apply (Parts.basic (α := 1) (β := 0) (Or.inl ⟨rfl,rfl⟩)).relax
    simp [panelBound]
    exact_mod_cast hs
  | cons p l ih =>
    change ((decide (a ≤ p.b ∧ p.b ≤ 1) && localTest c e a p.b p.w p.method) &&
        testRow c e l p.b (s-p.w)) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha,hb⟩,hp⟩,hs⟩ := h
    have hx : (p.b:ℝ) ∈ Set.Icc (a:ℝ) 1 := by exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
    apply (Parts.join hx (local_sound hp) (ih hs)).relax
    push_cast
    linarith

end Inaba13.Reflect
