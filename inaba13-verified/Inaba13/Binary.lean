/-!
Integer predicates for checking directional integrals.
An angular coordinate u is encoded by P(1+u). A cell is encoded as six
successive streams of endpoints. The first byte of each stream gives its
length. Each endpoint occupies 23 bits, with a four-bit instruction.
The integer operations in the evaluator are primitives of the Lean kernel.
-/
namespace Inaba13.Fast

scoped infixl:65 " +ₙ " => Nat.add
scoped infixl:65 " -ₙ " => Nat.sub
scoped infixl:70 " *ₙ " => Nat.mul
scoped infixl:70 " /ₙ " => Nat.div
scoped infix:50 " ≤ₙ " => Nat.ble
scoped infix:50 " =ₙ " => Nat.beq
scoped infixl:60 " >>ₙ " => Nat.shiftRight
scoped infixl:55 " &ₙ " => Nat.land

def P : Nat := 2621440
def T : Nat := 5242880
def S : Nat := 10000000
def bad : Nat := 1000000000000000000000000000000

def small (x y : Nat) := bif x ≤ₙ y then x else y
def large (x y : Nat) := bif x ≤ₙ y then y else x
def sqr (x : Nat) := x *ₙ x

def cross (a b : Nat) :=
  4 *ₙ P *ₙ P +ₙ a *ₙ b -ₙ P *ₙ (a +ₙ b)
def gapP (a b : Nat) := P *ₙ (b -ₙ a)

def up (a b : Nat) :=
  let x := cross a b
  let y := gapP a b
  3 *ₙ S *ₙ P *ₙ P *ₙ (5 *ₙ sqr x +ₙ 4 *ₙ sqr y) /ₙ
    (x *ₙ (5 *ₙ sqr x +ₙ 9 *ₙ sqr y)) +ₙ 1

def down (a b : Nat) :=
  let x := cross a b
  let y := gapP a b
  3 *ₙ S *ₙ P *ₙ P *ₙ x /ₙ (sqr x +ₙ sqr y)

def basic (a b : Nat) :=
  75 *ₙ S +ₙ small (900 *ₙ S -ₙ 900 *ₙ down a b) (48 *ₙ up a b)

def charge (a b m n r : Nat) :=
  75 *ₙ S +ₙ r *ₙ small (75 *ₙ S) (79 *ₙ up a b) -ₙ
    (r *ₙ 75 *ₙ (S *ₙ S *ₙ S /ₙ (m *ₙ n)))

def lhs (m n : Nat) := 79 *ₙ P *ₙ P *ₙ m *ₙ n
def rhs (a b : Nat) := 25 *ₙ S *ₙ S *ₙ cross a b

def high (a b m n : Nat) :=
  (rhs a a ≤ₙ lhs m m) && (rhs b b ≤ₙ lhs n n)
def low (a b m n : Nat) :=
  (lhs m m ≤ₙ rhs a a) && (lhs n n ≤ₙ rhs b b) && (lhs m n ≤ₙ rhs a b)

structure Frame where
  L : Nat
  h : Nat
  X : Nat
  Y : Nat

namespace Frame

def dx (f : Frame) (x : Nat) :=
  let p := x *ₙ f.L
  (p -ₙ f.X) +ₙ (f.X -ₙ p)
def dy (f : Frame) (y : Nat) :=
  let p := y *ₙ f.L
  (p -ₙ f.Y) +ₙ (f.Y -ₙ p)

def norm (f : Frame) (x y : Nat) := 640 *ₙ T *ₙ (sqr (f.dx x) +ₙ 3 *ₙ sqr (f.dy y))
def slack (f : Frame) := T *ₙ f.h *ₙ f.L
def offset (f : Frame) := 1280 *ₙ T *ₙ f.L *ₙ (8 *ₙ f.L)
def left (f : Frame) (x y : Nat) :=
  1280 *ₙ f.L *ₙ ((8 +ₙ x) *ₙ f.L +ₙ f.Y -ₙ (f.X +ₙ y *ₙ f.L))
def right (f : Frame) (x y : Nat) :=
  1280 *ₙ f.L *ₙ ((8 +ₙ x +ₙ y) *ₙ f.L -ₙ (f.X +ₙ f.Y))
def dot (f : Frame) (x y a : Nat) :=
  f.left x y *ₙ (T -ₙ a) +ₙ f.right x y *ₙ a

def skipAt (f : Frame) (x y a : Nat) :=
  cross a a *ₙ sqr (f.norm x y +ₙ 10 *ₙ f.slack) ≤ₙ
    3 *ₙ P *ₙ P *ₙ sqr (f.dot x y a -ₙ f.offset)

def skip (f : Frame) (x y a b : Nat) := f.skipAt x y a && f.skipAt x y b

def need (f : Frame) (x y a : Nat) :=
  let d := f.norm x y -ₙ 12 *ₙ f.slack
  let u := f.dot x y a
  bif d =ₙ 0 then
    bif u +ₙ 20 *ₙ f.slack ≤ₙ f.offset then 0 else 2 *ₙ S
  else
    (S *ₙ (u -ₙ f.offset) +ₙ d -ₙ 1) /ₙ d

def roof (f : Frame) (a : Nat) :=
  large S (large
    (large (large (f.need 1 1 a) (f.need 3 1 a)) (large (f.need 5 1 a) (f.need 2 2 a)))
    (large (large (f.need 4 2 a) (f.need 1 3 a)) (large (f.need 3 3 a) (f.need 5 3 a))))

def price (f : Frame) (a b : Nat) :=
  let m := f.roof a
  let n := f.roof b
  bif (m ≤ₙ 15000000) && (n ≤ₙ 15000000) then
    bif high a b m n then charge a b m n 12
    else bif low a b m n then charge a b m n 1 else basic a b
  else basic a b

def choiceX (k : Nat) :=
  bif k ≤ₙ 2 then 1 +ₙ 2 *ₙ k else
    bif k ≤ₙ 4 then 2 *ₙ (k -ₙ 2) else 1 +ₙ 2 *ₙ (k -ₙ 5)
def choiceY (k : Nat) := bif k ≤ₙ 2 then 1 else bif k ≤ₙ 4 then 2 else 3

def unitFee (f : Frame) (a b k : Nat) :=
  bif k =ₙ 0 then basic a b else
  bif k =ₙ 1 then f.price a b else
  let z := k -ₙ 2
  bif (z ≤ₙ 7) && f.skip (choiceX z) (choiceY z) a b then 75 *ₙ S else bad

def run (f : Frame) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun a _ => bif a =ₙ T then 0 else bad)
    (fun _ tail a w =>
      let b := w &ₙ 8388607
      let k := (w >>ₙ 23) &ₙ 15
      bif (a ≤ₙ b) && (b ≤ₙ T) then
        (b -ₙ a) *ₙ f.unitFee a b k +ₙ tail b (w >>ₙ 27)
      else bad) n

def bill (f : Frame) (w : Nat) := f.run (w &ₙ 255) 0 (w >>ₙ 8)
def rest (w : Nat) := w >>ₙ (8 +ₙ 27 *ₙ (w &ₙ 255))
end Frame

open Frame in
def fee (L h i j w : Nat) :=
  let r := 2 *ₙ L
  let x := 2 *ₙ i +ₙ j
  let y := i +ₙ 2 *ₙ j
  let w₁ := rest w
  let w₂ := rest w₁
  let w₃ := rest w₂
  let w₄ := rest w₃
  let w₅ := rest w₄
  bill ⟨L,h,r +ₙ x,r +ₙ j⟩ w +ₙ
  bill ⟨L,h,r +ₙ y,r -ₙ i⟩ w₁ +ₙ
  bill ⟨L,h,r +ₙ j -ₙ i,r -ₙ (i +ₙ j)⟩ w₂ +ₙ
  bill ⟨L,h,r -ₙ x,r -ₙ j⟩ w₃ +ₙ
  bill ⟨L,h,r -ₙ y,r +ₙ i⟩ w₄ +ₙ
  bill ⟨L,h,r +ₙ i -ₙ j,r +ₙ (i +ₙ j)⟩ w₅

def pay (L h i j w : Nat) := (fee L h i j w +ₙ 900 *ₙ P -ₙ 1) /ₙ (900 *ₙ P)

end Inaba13.Fast
