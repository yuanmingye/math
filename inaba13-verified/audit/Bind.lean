import Target
import Inaba13.Many.Main

/-! Each proof is a single reference. There is no argument for a table,
    a bound on the diameter of the input, or a numerical oracle. -/
namespace CoinTarget

theorem basic : thirteen := @Inaba13.thirteen_plane
theorem stronger : withClearance := @Inaba13.Many.plane
theorem finiteA : atMostThirteen := @Inaba13.cover_plane
theorem finiteB : atMostThirteen := @Inaba13.Many.cover_plane

#print axioms basic
#print axioms stronger
#print axioms finiteA
#print axioms finiteB

end CoinTarget

/- Negative control on the original complex-plane interface. The two
   candidates have the same geometry and the same standard axiom list.
   Only the second can be assigned without supplying TableBounds. -/
#check Inaba13.thirteen_of_table
#check Inaba13.thirteen
#print axioms Inaba13.thirteen_of_table
#print axioms Inaba13.thirteen

example : ∀ p : Fin 13 → ℂ, Inaba13.DiskCover13 p := by
  fail_if_success exact @Inaba13.thirteen_of_table
  exact @Inaba13.thirteen
