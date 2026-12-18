import Inaba13.MassTree
import Inaba13.Checks.W01
import Inaba13.Checks.R1035
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass19_0_0 : MassTree weights1 2560 1 rx1035 ry1035 2070 21100131000 5127 6 := .batch 5127 6 (by decide +kernel)
theorem mass19_0_6 : MassTree weights1 2560 1 rx1035 ry1035 2070 21100131000 5133 6 := .batch 5133 6 (by decide +kernel)
theorem mass19_0_12 : MassTree weights1 2560 1 rx1035 ry1035 2070 21100131000 5139 1 := .batch 5139 1 (by decide +kernel)
theorem mass19_0 : MassTree weights1 2560 1 rx1035 ry1035 2070 21100131000 5127 13 :=
  (MassTree.append mass19_0_0 (MassTree.append mass19_0_6 mass19_0_12))
end Inaba13.Fast
