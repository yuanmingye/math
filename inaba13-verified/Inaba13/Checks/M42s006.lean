import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1545
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass42_6_360 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34634 4 := .batch 34634 4 (by decide +kernel)
theorem mass42_6_364 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34654 1 := .batch 34654 1 (by decide +kernel)
theorem mass42_6 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34634 5 :=
  (MassTree.append mass42_6_360 mass42_6_364)
end Inaba13.Fast
