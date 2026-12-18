import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R619
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass10_2_300 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2770 10 := .batch 2770 10 (by decide +kernel)
theorem mass10_2_310 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2780 10 := .batch 2780 10 (by decide +kernel)
theorem mass10_2_320 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2790 7 := .batch 2790 7 (by decide +kernel)
theorem mass10_2 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2770 27 :=
  (MassTree.append mass10_2_300 (MassTree.append mass10_2_310 mass10_2_320))
end Inaba13.Fast
