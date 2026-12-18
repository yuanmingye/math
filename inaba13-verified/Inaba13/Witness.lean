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
