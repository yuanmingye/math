import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R1093
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass15_5_425 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4924 5 := .batch 4924 5 (by decide +kernel)
theorem mass15_5_430 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4929 5 := .batch 4929 5 (by decide +kernel)
theorem mass15_5_435 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4934 5 := .batch 4934 5 (by decide +kernel)
theorem mass15_5_440 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4939 1 := .batch 4939 1 (by decide +kernel)
theorem mass15_5 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4924 16 :=
  (MassTree.append (MassTree.append mass15_5_425 mass15_5_430) (MassTree.append mass15_5_435 mass15_5_440))
end Inaba13.Fast
