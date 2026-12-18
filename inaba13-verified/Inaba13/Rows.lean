import Inaba13.Binary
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
