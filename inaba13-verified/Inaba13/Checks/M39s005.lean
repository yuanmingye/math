import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1301
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass39_5_360 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29162 4 := .batch 29162 4 (by decide +kernel)
theorem mass39_5_364 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29182 1 := .batch 29182 1 (by decide +kernel)
theorem mass39_5 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29162 5 :=
  (MassTree.append mass39_5_360 mass39_5_364)
end Inaba13.Fast
