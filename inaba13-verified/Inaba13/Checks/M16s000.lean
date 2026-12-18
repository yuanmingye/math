import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R538
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass16_0_0 : MassTree weights0 1216 1 rx538 ry538 1076 10967990800 2394 11 := .batch 2394 11 (by decide +kernel)
theorem mass16_0_11 : MassTree weights0 1216 1 rx538 ry538 1076 10967990800 2405 11 := .batch 2405 11 (by decide +kernel)
theorem mass16_0_22 : MassTree weights0 1216 1 rx538 ry538 1076 10967990800 2416 11 := .batch 2416 11 (by decide +kernel)
theorem mass16_0_33 : MassTree weights0 1216 1 rx538 ry538 1076 10967990800 2427 1 := .batch 2427 1 (by decide +kernel)
theorem mass16_0 : MassTree weights0 1216 1 rx538 ry538 1076 10967990800 2394 34 :=
  (MassTree.append (MassTree.append mass16_0_0 mass16_0_11) (MassTree.append mass16_0_22 mass16_0_33))
end Inaba13.Fast
