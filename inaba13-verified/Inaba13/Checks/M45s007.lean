import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1788
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass45_7_357 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40091 3 := .batch 40091 3 (by decide +kernel)
theorem mass45_7_360 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40106 3 := .batch 40106 3 (by decide +kernel)
theorem mass45_7_363 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40121 2 := .batch 40121 2 (by decide +kernel)
theorem mass45_7 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40091 8 :=
  (MassTree.append mass45_7_357 (MassTree.append mass45_7_360 mass45_7_363))
end Inaba13.Fast
