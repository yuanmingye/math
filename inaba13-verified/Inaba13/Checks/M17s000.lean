import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R547
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass17_0_0 : MassTree weights0 1216 1 rx547 ry547 1094 11151470200 2441 11 := .batch 2441 11 (by decide +kernel)
theorem mass17_0_11 : MassTree weights0 1216 1 rx547 ry547 1094 11151470200 2452 11 := .batch 2452 11 (by decide +kernel)
theorem mass17_0_22 : MassTree weights0 1216 1 rx547 ry547 1094 11151470200 2463 7 := .batch 2463 7 (by decide +kernel)
theorem mass17_0 : MassTree weights0 1216 1 rx547 ry547 1094 11151470200 2441 29 :=
  (MassTree.append mass17_0_0 (MassTree.append mass17_0_11 mass17_0_22))
end Inaba13.Fast
