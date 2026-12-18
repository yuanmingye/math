/-!
Run with Lean 4.24.0 alone. No Mathlib, Lake, Python or network is needed.
Derived by examples/mini.py from 1920 trapezoids, the integer evaluator, 26 weight
certificates, 108 ray directions, 3 rejection tests and a 13-point witness.
It verifies numerical data only. For the deductions over the reals, see
QuickCheck.lean and examples/Instance.lean. The universal theorem is in
Inaba13.lean and the end-to-end verification is described in README.md.
-/

namespace Inaba13.Fine
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def N : Nat := 6400
def D : Nat := 30000000000
def height (i : Nat) : Nat := ((79*N*N - 75*i*i)*D*D)/(225*N*N)
def guess (x : Nat) := Nat.rec (motive := fun _ => Nat) D
  (fun _ a => (a + x / a)/2) 9

def lo (i : Nat) : Nat :=
  let x := height i
  let a := guess x
  if a*a ≤ x then a else if (a-1)*(a-1) ≤ x then a-1 else 0

def w (i : Nat) : Nat := D - (lo i + lo (N-i))
def acc (m : Nat) : Nat := Nat.rec 0 (fun i r => r + (w i + w (i+1))) m

theorem numeric : acc 1920 = 11290796200280 ∧ w 1920 = 0 := by decide +kernel
#print axioms numeric
end Inaba13.Fine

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

namespace Inaba13.Fast

def word (data slot : Nat) := (data >>ₙ (24 *ₙ slot)) &ₙ 16777215

def join (pivot : Nat) (g h : Nat → Nat) (i : Nat) : Nat :=
  bif i ≤ₙ pivot then g i else h i

def limit : Nat := 16777215
def leaf (b n data i : Nat) :=
  bif (b ≤ₙ i) && (i +ₙ 1 ≤ₙ b +ₙ n) then limit -ₙ word data (i -ₙ b) else limit

def chunk (b width pack i : Nat) := pack >>ₙ (width *ₙ (i -ₙ b))

def cells (L h b n data : Nat) (c : Nat → Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i v =>
    let q := word data i
    let u := b +ₙ i
    ((q =ₙ 0) || (pay L h (u /ₙ L) (Nat.mod u L) (c i) +ₙ q ≤ₙ limit)) && v) n

/-- A proof tree whose indices are the actual functions used by the mass check. -/
inductive Certified (L h : Nat) : (Nat → Nat) → Prop where
  | block (b n data : Nat) (c : Nat → Nat) (ht : cells L h b n data c = true) :
      Certified L h (leaf b n data)
  | fork {g f : Nat → Nat} (pivot : Nat) (hg : Certified L h g) (hf : Certified L h f) :
      Certified L h (join pivot g f)

def ordered (w : Nat → Nat) (L x y : Nat) :=
  bif x ≤ₙ y then w (y *ₙ L +ₙ x) else w (x *ₙ L +ₙ y)

def lookup (w : Nat → Nat) (L i j : Nat) :=
  bif 2 *ₙ i +ₙ j ≤ₙ L then w (i *ₙ L +ₙ j) else
  bif 2 *ₙ L ≤ₙ 2 *ₙ j +ₙ i then w ((L -ₙ j) *ₙ L +ₙ (L -ₙ i)) else
  bif j ≤ₙ L -ₙ i then ordered w L (L -ₙ i -ₙ j) j else
    ordered w L (L -ₙ i) (i +ₙ j -ₙ L)

def access (w : Nat → Nat) (L x y : Nat) :=
  bif x ≤ₙ y then lookup w L y x else lookup w L x y

/-- Hexagonal rounding. The three floors resolve the perpendicular
bisectors of the six shortest lattice vectors. -/
def hexU (a c : Nat) := (a +ₙ c +ₙ 2) /ₙ 3
def hexV (b c : Nat) := (b +ₙ 1 -ₙ c) /ₙ 3
def floorA (x y : Nat) := (2 *ₙ x +ₙ y) >>ₙ 33
def floorB (x y : Nat) := (x +ₙ 2 *ₙ y) >>ₙ 33
def floorC (x y : Nat) := (x -ₙ y) >>ₙ 33

def query (w : Nat → Nat) (L q u v : Nat) :=
  let x := (2 *ₙ q +ₙ 1) *ₙ u
  let y := (2 *ₙ q +ₙ 1) *ₙ v
  let c := floorC x y
  access w L (Nat.mod (hexU (floorA x y) c) L) (Nat.mod (hexV (floorB x y) c) L)

def rayNumber (rx : Nat) (k : Nat) :=
  (rx >>ₙ (32 *ₙ k)) &ₙ 4294967295

def tally (w : Nat → Nat) (L q x y n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i z =>
    z +ₙ query w L q (rayNumber x i) (rayNumber y i)) n

def portion (w : Nat → Nat) (L q s x y n cap : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i z =>
    (tally w L (q +ₙ s *ₙ i) x y n ≤ₙ cap) && z)

end Inaba13.Fast

/-! A small executable arithmetic certificate for the two direction
vectors of a polar grid. Both are lists of nonnegative 32-bit entries,
packed in little-endian order in a natural number. -/
namespace Inaba13.Fast

def B32 : Nat := 4294967296
def prec : Nat := 1000000000000000
def thetaN (k i : Nat) := 3141592653589793 *ₙ (2 *ₙ i +ₙ 1) /ₙ (24 *ₙ k)
def powerN (x n : Nat) :=
  Nat.rec (motive := fun _ => Nat) prec (fun i v =>
    v *ₙ x /ₙ (prec *ₙ (i +ₙ 1))) n
def cosP (x : Nat) :=
  prec +ₙ powerN x 4 +ₙ powerN x 8 +ₙ powerN x 12 +ₙ powerN x 16
def cosN (x : Nat) :=
  powerN x 2 +ₙ powerN x 6 +ₙ powerN x 10 +ₙ powerN x 14 +ₙ powerN x 18
def sinP (x : Nat) :=
  powerN x 1 +ₙ powerN x 5 +ₙ powerN x 9 +ₙ powerN x 13 +ₙ powerN x 17
def sinN (x : Nat) :=
  powerN x 3 +ₙ powerN x 7 +ₙ powerN x 11 +ₙ powerN x 15
def numY (x : Nat) := (sinP x -ₙ sinN x) *ₙ 577350269189625 /ₙ prec
def numX (x : Nat) := (cosP x -ₙ (cosN x +ₙ numY x)) /ₙ 2
def bitsN (u : Nat) := u *ₙ B32 /ₙ prec

def checkRay (K rx ry i : Nat) : Bool :=
  let t := thetaN K i
  (sinN t ≤ₙ sinP t) && (cosN t +ₙ numY t ≤ₙ cosP t) &&
    (rayNumber ry i ≤ₙ rayNumber rx i) && (bitsN (numX t) =ₙ rayNumber rx i) && (bitsN (numY t) =ₙ rayNumber ry i)

def checkRays (K rx ry : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i v =>
    checkRay K rx ry i && v) (2 *ₙ K)

end Inaba13.Fast

/-! Block composition is a proof, including the starting index of the
second portion. The step and angular data stay fixed throughout a block. -/
namespace Inaba13.Fast

inductive MassTree (w : Nat → Nat) (L s x y n cap : Nat) : Nat → Nat → Prop where
  | batch (q count : Nat) (proof : portion w L q s x y n cap count = true) :
      MassTree w L s x y n cap q count
  | append {q len r : Nat}
      (lo : MassTree w L s x y n cap q len)
      (hi : MassTree w L s x y n cap (q + s * len) r) :
      MassTree w L s x y n cap q (len + r)

end Inaba13.Fast

open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
def rx54 : Nat := 0x4a35fd654ad468294b725fa94c0fe2f24cacf1104d4989124de5aa074e8152fe4f1c83074fb739345051749650eb343f51847743521d3cb652b583ab534d4b3a53e49277547b587a55119c5b55a75d32563c9a1856d152285765847d57f93031588c5463591ef02e59b102b25a428b0d5ad3885f5b63f9c85bf3de6b5c83356a5d11fde75da037075e2ddfef5ebaf7c55f477dae5fd370d4605ed05d60e99b746173d14361fd70f5628679b5630eeab16396c317641e021564a4a6db652ab09965b01e826634efc766b9239c673cb93567bfafc86842068b68c3bcb56944d17e69c544206a4513d56ac43fd76b42c7636bc0a9b66c3de60e6cba7bab6d3669cb6db1afb16e2c4c9e6ea63fd66f1f889c6f982637701017eb70875d0170fdf4c17173de7371e91963725da4db72d180297344aa9973b7237b7428ea1e7499fdd2750a5dea757a09b975e90092765741ca76c4ccb97731a0b4779dbd14780921337873cc6c78ddbe1a7946f59979af72497a1733877a7e38b47ae481317b4a0c617baed9a87c12e86a7c76380c7cd8c7f77d3a97927d9ba6467dfbf37e7e5b7ea67eba472a7f184c797f758e017fd20b33
def ry54 : Nat := 0x4997205148f7d1e14858130b47b7e4c54717480646763dc545d4c6fa4532e49e449097ab43ede119434ac1e542a73b0842034d80415efa4940ba425f401526c03f6fa86c3ec9c8603e23879c3d7ce7213cd5e7ee3c2e8b063b86d16a3adebc1c3a364c1f398d827738e46028383ae637379115a736e6ef80363c74c63591a68134e685b8343b1372338f50b832e33e913236de08318a302530dd35f3302ff07c2f8260ca2ed487ea2e2666e72d77fece2cc950aa2c1a5d892b6b26792abbac872a0bf0c2295bf43828abb7f927fb3d14274a849926998f9725e85f202536f4452485501723d373a723216007226f164b21bc97832109e4c42056ff211fa3e7ad1ef09f7c1e3d27a21d8981331cd5ad451c21aced1b6d813f1ab92b511a04ac391950050e189b36e417e642d4173129f3167bed5815c68e1b15110d53145b6c1813a5ab8112efcca71239d0a11183b88810cd85741017387e0f60d2bf0eaa55500df3c14a0d3d17c60c8659dd0bcf88aa0b18a5450a61b0c809aaac4d08f398ef083c77c6078549ee06ce10800616cc97055f7f4c04a829bb03f0ccfd03396a2d0282026601ca96c20113285c005bb84d
theorem rays54 : checkRays 54 rx54 ry54 = true := by decide +kernel
end Inaba13.Fast

namespace Inaba13.Regression
open Fast
set_option maxHeartbeats 0
set_option maxRecDepth 20000

-- First annulus, 108 directions referencing 26 representatives.
def d0 : Nat := 0x674bf4
def f0 : Nat → Nat := leaf 26774 1 d0
theorem p0 : Certified 1216 248 f0 :=
  .block 26774 1 d0 (fun _ => 0x1a00000333feac5c0000027f1515481f5a0ab4000000568000000ad00000057e0a62a03ac04c00000830051051a00000102eef4605ddc039eed1672b744063fb444c36ef8980000023827424704d42868000003e3ecc17c7d8e2e000001bc911337012f02d48bc25844c007a22488f44440a) (by decide +kernel)
def d1 : Nat := 0x6745e1
def f1 : Nat → Nat := leaf 27989 1 d1
theorem p1 : Certified 1216 248 f1 :=
  .block 27989 1 d1 (fun _ => 0xd00000199ff5e2e0000014e1310261f6f54477f60cb4000000568000000ad000000543c32298f6804c00000830052051a00000102c1f860583c839da516728c46064bb8c4c4e850980000023d122247a230401128058d0000007ccc242f998341be089b37310102d1e60257f3f0079c9688f392809) (by decide +kernel)
def d2 : Nat := 0x673720
def f2 : Nat → Nat := leaf 29204 1 d2
theorem p2 : Certified 1216 248 f2 :=
  .block 29204 1 d2 (fun _ => 0x3400000667fdd0b8000015725600a9508993d633023f966540cda010b4000000568000000ad000000509aaa291b5444c00000830047051a00000102947060528b839c584672609e0657cdc4c663889800000241ff02483fcc402244858d0000007d1a942fa35141bf7e6b37609502cf4a6257a44807971a08f2e2f09) (by decide +kernel)
def d3 : Nat := 0x671a62
def f3 : Nat → Nat := leaf 30419 1 d3
theorem p3 : Certified 1216 248 f3 :=
  .block 30419 1 d3 (fun _ => 0x1a00000333ff305c00000ad623b0564490ca4be501139bba9e902a085a0000002b400000056800000267e051453b8c2600000418018028d00000081332c30266441cd8343391a260331f9e263f0504c000001237701246ed62019af42c68000003eb47117d68d80e079401c00003378fec02ccb8825755c00791ae08f23570a) (by decide +kernel)
def d4 : Nat := 0x66eb8e
def f4 : Nat → Nat := leaf 31634 1 d4
theorem p4 : Certified 1216 248 f4 :=
  .block 31634 1 d4 (fun _ => 0x1a00000333ff985c00000af3101057aa6cca8d08810b612a9cb805085a0000002b40000005680000024b02a1419e00260000041800b028d000000811bd8302379c1ccd7db3903a4033815c264aff04c00000125ef9124bde820223782c68000003edb8a17db70a0e132781c0000337bf0802ca3042570858078c5388f18a20a) (by decide +kernel)
def d5 : Nat := 0x66a856
def f5 : Nat → Nat := leaf 32849 1 d5
theorem p5 : Certified 1216 248 f5 :=
  .block 32849 1 d5 (fun _ => 0x34000006680038b80000161fe080b1d62195835f82096c2535bcba10b4000000568000000ad00000045c78427c03f44c0000082fffa051a00000102087860410c839853b671d992067c7544cae0d09800000250d2624a1a38405578058d0000007e05282fc0a3c1c3d5c337edeb02c7b18256bc0407870a08f0e0f09) (by decide +kernel)
def d6 : Nat := 0x665231660d4d
def f6 : Nat → Nat := leaf 34063 2 d6
theorem p6 : Certified 1216 248 f6 :=
  .block 34063 2 d6 (chunk 0 1075 0x6800000cd003017000002cb310816840f32bbc7803fbc8227a3a640e7d4329903300a5a0000002b4000000568000002118ce13a677e2600000417fe8828d00000080ec56301d8981cb793b38d591034468c26632004c0000012ae401255c7620333d02c68000003f299017e53160e2a27d9c0e4b01629df12b386203c0e884781ce8486800000cd117417000002d0472c16aedeb2c20c403f243c279450c0df10d018000052f9f2616b4000000568000000ad0000003fd86a26fb8d84c0000082ee8d051a000001010aa860215283929176711aa0069a66c4ce8510980000025bf7024b7ecc406eed058d0000007e40ee2fc81c81c4bc13380aa502cafdc257262007953a88f2a7009) (by decide +kernel)
def d7 : Nat := 0x65eb7565a271
def f7 : Nat → Nat := leaf 35278 2 d7
theorem p7 : Certified 1216 248 f7 :=
  .block 35278 2 d7 (chunk 0 1075 0x340000066802f8b80000169317a0b6405d962f6181f392b13c07ac06c8ff40c000029726780b5a0000002b4000000568000001f4f4f136ce882600000417fce828d00000080d428301a83c1cac5eb38bdfa034aa0a266f4a84c0000012d5fe125abf2203bba82c68000003f507e17ea0f20e359599c2585816167a12b134a03be530477c6a8486800000cd11a717000002d7a25816f07e32cbb1a03dea1a2772d000d0021818000052bcdbe16b4000000568000000ad0000003c31da2685dac4c0000082ee5a051a00000100d980601b2d839121d670ea3206a6fa44d00e589800000260f3024c1e4c407fe2858d0000007e8ee02fd1dac1c62afb38394402c88be256db5407900c88f201409) (by decide +kernel)
def d8 : Nat := 0x653d05
def f8 : Nat → Nat := leaf 36493 1 d8
theorem p8 : Certified 1216 248 f8 :=
  .block 36493 1 d8 (fun _ => 0x6800000cd11e217000002defa68172e3e32d491803cc8a227533f40c0ecd8180000527f91616b4000000568000000ad000000388e52261059c4c0000082ee1a051a00000100a7bc6014f5038fac6670b8fa06b3a2c4d199f89800000265f0c24cbbf44090d1058d0000007edcb62fdb9581c7985b3867ae02c62322569198078aef88f15da09) (by decide +kernel)
def d9 : Nat := 0x64e79964b83c
def f9 : Nat → Nat := leaf 37707 2 d9
theorem p9 : Certified 1216 248 f9 :=
  .block 37707 2 d9 (chunk 0 1129 0x6800000cd122417327a80e0c7bc5c18f502ed18265b9ab607775384e6a99898000002c7446a4842483168000000ad00000015a00000069dba80c00000966c2d105dbb00a3400000200eac0c01d53071c622ce10ddc0d80c289a6500130000004d5e4449abc608143710b1a000000fe54e05fca9983920886712bc605878604ac91b80f0bc511e1780121a000003348dcc5d84370385db2170bb5a2e00000178cdb32e1c8903b4d0e27295f04c0000014effe5214e581ab4000000568000000ad000000323d3606000004a7bc9882dc89051a000000ffa3ac5ff4730389a2666ff00a06d2b704d55e58980000027138624e26f840aa18058d0000007f18402fe306c1c87ce338842c02c97b8256fd2c07994308f328109) (by decide +kernel)
def d10 : Nat := 0x64b2c7649c2d
def f10 : Nat → Nat := leaf 38922 2 d10
theorem p10 : Certified 1216 248 f10 :=
  .block 38922 2 d10 (chunk 0 1129 0x34000006689370bb6846070d6c62e1ad785c000002f410165c935e07578e04e31768980000028abb0a408bb03568000000ad00000015a00000062a0c40c000009497bb105db260a340000020084d8c0109607195f4ce0a8180d9a6c09a9710130000004dfeb049bfd3881652d0b1a000000fef0245fde020394dd667187cc0582d744ac02500f01c711e029e121a000003348f005e73d083896e01712db62e0000017c35132e954403a5632270d7644c0000012ffca51d596e1ab4000000568000000ad0000002e8baa24c6180416e20820d0000007fb7f02ff6fcc1c40b6038000066fbbb406dfb604d6f380980000027640424ec7f440baf1060d0000007f65f62fecbd81c9e87b38b25702c71f2256b4e407944108f287d09) (by decide +kernel)
def d11 : Nat := 0x648e46
def f11 : Nat → Nat := leaf 40137 1 d11
theorem p11 : Certified 1216 248 f11 :=
  .block 40137 1 d11 (fun _ => 0x6800000cd241517d8c0c0e33df45c67bc0b8000005fde26cbc1fb40e5add09bcaa8130000004abf784957ec8110ebe51960f81eb4000000568000000ad0000002add50244e7ec416df6020d0000007f9db82ff3b5c1c3424038000066f867806eccdc4d88b58980000027b4a424f671840cbc7860d0000007fb3922ff67101cb52a338e04f02c4cb62566da0078f4f88f1e9a09) (by decide +kernel)
def d12 : Nat := 0x6481776472c4
def f12 : Nat → Nat := leaf 41351 2 d12
theorem p12 : Certified 1216 248 f12 :=
  .block 41351 2 d12 (chunk 0 1183 0x34000006692388c0a39e0720f1c2e41e245c000003053a165eeac2071163c4db1b20980000024e9d6249d398078e6ba8ab2720f5a0000002b40000005680000013991711eb8c620b6e401068000003fc19817f83260e13ae41c0000337a824037cffa26d13044c000001402c11280578206e4a830680000040008918001080e65db19c870a816140012b13ac03c5370478a6b8480000000d0000019a6b943092d641c99318b9325e17000000c2502997dd0181c1993136776e260000009321009263fb01b387ea24358c3d68000000ad00000015a00000048479846da54082ca37041a000000fe30bc5fc615038028666eb1f0070d3784dc75289800000286b7a250d6e040e4e1858d0000007feee22ffddb01cc357b38fc9402c82fc256daa8079dc588f3b8609) (by decide +kernel)
def d13 : Nat := 0x64674a645918
def f13 : Nat → Nat := leaf 42565 2 d13
theorem p13 : Certified 1216 248 f13 :=
  .block 42565 2 d13 (chunk 0 1183 0x3400000669b188c4335c072d3642e5a6b45c0000030f365660419a06ec07c4d6cd409800000245406248a7f805ce77a86ffc40f5a0000002b4000000568000001033a61179bbe22f32944164e8028d0000007efd122fdfa101c00003373c8b038d5b026f0c184c00000145e61128bba2207ad182c6800000401e301803c560e6cef99c95280162f3f12b4a6603cc7744798ec0486800000cd478e18bf66c0e650a05cca118b8000006262a4cc188f80dc3ba09ab49d130000004866f8490cdc809fb1850a6b241eb4000000568000000ad0000001d1f1a228132c415c39820d0000007e91142fd22145c0000037996b66dd5c2072e8a84e0786898000002923d0252478c40fde7060d000000802a0630053f81cd173b3918b502cb98a257483c07ac4708f588909) (by decide +kernel)
def d14 : Nat := 0x645ce6644eda
def f14 : Nat → Nat := leaf 43780 2 d14
theorem p14 : Certified 1216 248 f14 :=
  .block 43780 2 d14 (chunk 0 1210 0xd0000019a6d3e3186a301cd0408b9a07c17000000c53f359841ec01b4a67134f51e260000008f82f091f05911339780266d81427816082d00000015a0000002b400000072b8d889e7b2113caea20b25881468000003f70b917ee1680e000019b8fcb01ca149137ef9c26000000a4393094872110419761634000002022710c044dd073c142ce55f740b0ea189593fa01e509e23ca12824340000066a4000c7ee28073957e2e72ae85c00000318c4e661870606c8e484d2b7f8980000023c0ba247803803f6d728317630f5a0000002b4000000568000000ca84d110264c2204764415c00828d0000007e74fe2fce9e85c00000377d6566d99f6073c5f04e224b098000002975a6252eb38410e9a060d00000080777e300eee81ce7f6b39466702c954425702d007a77b08f4ef109) (by decide +kernel)
def d15 : Nat := 0x6445c16437ea
def f15 : Nat → Nat := leaf 44994 2 d15
theorem p15 : Certified 1216 248 f15 :=
  .block 44994 2 d15 (chunk 0 1237 0x340000066a43c8c9e04307401b82e8035c5c0000031e4ba662433c06b0b5c4cfdf789800000234ef82469ddc42efad005dd88501ee2a20b4000000568000000ad0000001585b621889b4430fdf082b788051a000000fcb1205f96218b8000006ec1b4cdab9f80e94a989c7a8c13000000538f5c4a71e90823e960c1a0000010189b8603134839fcc7672e7d6058e3044ad7cb00f457e11e8af2120000000340000066acee8cbd75407455882e8aafc5c00000321f43662bdc606a7a244ced3a09800000232ff22465fd00205b587050000059df03404b40000005680000008f4781085426210a2b441530f828d0000007deadc2fbd5a45c00000370f2f66cb1fc075f1704e64e1098000002a302a2546040412781860d00000080b26c30164c41cf5fcb39625b02ccc54257715c07b61388f6c2209) (by decide +kernel)
def d16 : Nat := 0x6430396428fd
def f16 : Nat → Nat := leaf 46208 2 d16
theorem p16 : Certified 1216 248 f16 :=
  .block 46208 2 d16 (chunk 0 1183 0x340000066af1683a6039174c0682e00000193a19331b8c803484242660ba44c00000115fca122bf8a207b8ec00f5e9070500000599c5a204b4000000568000000705d11045cc8208ad181068000003ee6cd17dcd902e000001b7896b3638cd03b6b8c274043c4c0000015416012a82b6209c124306800000407fe3180ffbc0e8632d9cc7ea816546412b96a803d8b1447b1600486800000cd7f5c07513a22ea27305c0000032ad06663e7fa0687fd44cb1a20980000022a17424542d4306800000cff21c09fe1b6b2baa9c1168000000ad0000000a2ab22003c984006f2820d0000007d5e982fabd1c5c00000369cbd66bc016078300c4ea97d898000002aec6a255d8c0414052860d00000080ed2c301da441d03f1b397e2b02d03aa257e07807c4b808f896b09) (by decide +kernel)
def tab : Nat → Nat :=
  (join 36492 (join 31633 (join 29203 (join 27988 f0 f1) (join 30418 f2 f3)) (join 34062 (join 32848 f4 f5) (join 35277 f6 f7))) (join 41350 (join 38921 (join 37706 f8 f9) (join 40136 f10 f11)) (join 43779 (join 42564 f12 f13) (join 44993 f14 (join 46207 f15 f16)))))
theorem tab_valid : Certified 1216 248 tab :=
  (Certified.fork 36492 (Certified.fork 31633 (Certified.fork 29203 (Certified.fork 27988 p0 p1) (Certified.fork 30418 p2 p3)) (Certified.fork 34062 (Certified.fork 32848 p4 p5) (Certified.fork 35277 p6 p7))) (Certified.fork 41350 (Certified.fork 38921 (Certified.fork 37706 p8 p9) (Certified.fork 40136 p10 p11)) (Certified.fork 43779 (Certified.fork 42564 p12 p13) (Certified.fork 44993 p14 (Certified.fork 46207 p15 p16)))))

def cert : Nat := 0x1a00000333feac5c0000027f1515481f5a0ab4000000568000000ad00000057e0a62a03ac04c00000830051051a00000102eef4605ddc039eed1672b744063fb444c36ef8980000023827424704d42868000003e3ecc17c7d8e2e000001bc911337012f02d48bc25844c007a22488f44440a
theorem cost : pay 1216 248 22 22 cert = 10007543 := by decide +kernel

-- Charge one unit of 10⁻⁷ less than the computed fee.
example : cells 1216 248 26774 1 (16777215 - 10007542) (fun _ => cert) = false := by
  decide +kernel

-- Change the low bit of the first direction component.
example : checkRays 54 (rx54 + 1) ry54 = false := by decide +kernel

-- Test an impossible zero limit on the first angular sum.
example : portion tab 1216 76 1 rx54 ry54 108 0 1 = false := by decide +kernel

theorem ring_data : MassTree tab 1216 1 rx54 ry54 108 1094526000 76 1 :=
  .batch 76 1 (by decide +kernel)

#print axioms rays54
#print axioms cost
#print axioms tab_valid
#print axioms ring_data
end Inaba13.Regression

/-!
Executable geometry certificate. An input coordinate is an integer divided
by d, and an output coordinate is an integer divided by 10^8. Equal output
centres mean that the same disk is used more than once.
-/
namespace Inaba13.Witness

abbrev Point := Int × Int

def scale : Int := 100000000

def hit (d : Int) (x c : Point) : Bool :=
  decide ((scale*x.1 - d*c.1)^2 + (scale*x.2 - d*c.2)^2 < ((scale-4)*d)^2)

def apart (a b : Point) : Bool :=
  decide (a = b) || decide ((2*scale+8)^2 ≤ (a.1-b.1)^2 + (a.2-b.2)^2)

/-- Checked using only integer arithmetic and finite lists. -/
def check {n : Nat} (d : Int) (p c : Fin n → Point) : Bool :=
  decide (0 < d) && (List.finRange n).all fun i =>
    hit d (p i) (c i) && (List.finRange n).all fun j => apart (c i) (c j)

end Inaba13.Witness

namespace Instance
open Inaba13.Witness

def d : Int := 10
def p (i : Fin 13) : Point :=
  (#v[(0, 0),
   (20, 0),
   (10, 17),
   (-10, 17),
   (-20, 0),
   (-10, -17),
   (10, -17),
   (30, 17),
   (40, 0),
   (30, -17),
   (20, -34),
   (0, -34),
   (-20, -34)] : Vector Point 13)[i]
def c (i : Fin 13) : Point :=
  (#v[(-78662757, -51237399),
   (267571738, -62268569),
   (104007764, 243094884),
   (-72293908, 148661179),
   (-248595579, 54227475),
   (-85031606, -251135978),
   (91270066, -156702274),
   (273940587, 137630009),
   (443873410, 32165135),
   (261202889, -262167148),
   (261202889, -262167148),
   (84901217, -356600852),
   (-261333278, -345569682)] : Vector Point 13)[i]

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem checked : check d p c = true := by decide +kernel

#print axioms checked
end Instance
