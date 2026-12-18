import Inaba13.MassTree
import Inaba13.Checks.W02
import Inaba13.Checks.R1201
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass20_0_0 : MassTree weights2 34200 15 rx1201 ry1201 2402 24484306600 68356 5 := .batch 68356 5 (by decide +kernel)
theorem mass20_0_5 : MassTree weights2 34200 15 rx1201 ry1201 2402 24484306600 68431 5 := .batch 68431 5 (by decide +kernel)
theorem mass20_0 : MassTree weights2 34200 15 rx1201 ry1201 2402 24484306600 68356 10 :=
  (MassTree.append mass20_0_0 mass20_0_5)
end Inaba13.Fast
