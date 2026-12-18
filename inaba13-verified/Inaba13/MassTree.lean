import Inaba13.RayBits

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
