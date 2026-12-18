import Inaba13.MassTree
import Inaba13.Checks.W01
import Inaba13.Checks.R1030
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass18_0_0 : MassTree weights1 2560 1 rx1030 ry1030 2060 20998198000 5111 6 := .batch 5111 6 (by decide +kernel)
theorem mass18_0 : MassTree weights1 2560 1 rx1030 ry1030 2060 20998198000 5111 6 :=
  mass18_0_0
end Inaba13.Fast
