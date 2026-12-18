import Inaba13.Search

/-! Small kernel tests of the integer specification and the three search
primitives. These do not enumerate the full fallback for any nontrivial n. -/
namespace Inaba13.Witness.Tests

def origin : Point := (0, 0)
def two (a b : Point) (i : Fin 2) := if i.val = 0 then a else b
def p := two (0,0) (2,0)
def touching := two (0,0) (200000000,0)
def apartByEight := two (-4,0) (200000004,0)
def apartBySeven := two (-4,0) (200000003,0)
def close := two (0,0) (1,0)
def single := two (50000000,0) (50000000,0)
def directCase := two (0,0) (3,0)
def empty : Fin 0 → Point := fun _ => origin

-- Positivity, strict coverage and non-strict separation cutoffs.
example : check 0 empty empty = false := by decide +kernel
example : check (-1) p apartByEight = false := by decide +kernel
example : check 1 empty empty = true := by decide +kernel
example : hit 1 origin (99999995,0) = true := by decide +kernel
example : hit 1 origin (99999996,0) = false := by decide +kernel
example : check 1 p touching = false := by decide +kernel
example : check 1 p apartBySeven = false := by decide +kernel
example : check 1 p apartByEight = true := by decide +kernel
example : check 1 close single = true := by decide +kernel

-- A valid hint, an invalid hint followed by direct placement, and the
-- bounded search loop on an interval with a known first solution.
example : check 1 p (solve 1 p apartByEight) = true := by decide +kernel
example : check 1 directCase (solve 1 directCase single) = true := by decide +kernel
example : scan (fun k => decide (k % 7 = 2)) 8 10 = 16 := by decide +kernel
example : scan (fun _ => false) 8 10 = 18 := by decide +kernel
example : candidate 3 (fun _ : Fin 1 => (-1, 2)) 0 0 = (-133333334, -33333334) :=
  by decide +kernel

end Inaba13.Witness.Tests
