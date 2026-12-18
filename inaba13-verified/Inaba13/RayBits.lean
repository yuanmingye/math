import Inaba13.Rows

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
