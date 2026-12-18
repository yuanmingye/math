import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1545
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass42_2_120 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33434 4 := .batch 33434 4 (by decide +kernel)
theorem mass42_2_124 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33454 4 := .batch 33454 4 (by decide +kernel)
theorem mass42_2_128 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33474 4 := .batch 33474 4 (by decide +kernel)
theorem mass42_2_132 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33494 4 := .batch 33494 4 (by decide +kernel)
theorem mass42_2_136 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33514 4 := .batch 33514 4 (by decide +kernel)
theorem mass42_2_140 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33534 4 := .batch 33534 4 (by decide +kernel)
theorem mass42_2_144 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33554 4 := .batch 33554 4 (by decide +kernel)
theorem mass42_2_148 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33574 4 := .batch 33574 4 (by decide +kernel)
theorem mass42_2_152 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33594 4 := .batch 33594 4 (by decide +kernel)
theorem mass42_2_156 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33614 4 := .batch 33614 4 (by decide +kernel)
theorem mass42_2_160 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33634 4 := .batch 33634 4 (by decide +kernel)
theorem mass42_2_164 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33654 4 := .batch 33654 4 (by decide +kernel)
theorem mass42_2_168 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33674 4 := .batch 33674 4 (by decide +kernel)
theorem mass42_2_172 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33694 4 := .batch 33694 4 (by decide +kernel)
theorem mass42_2_176 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33714 4 := .batch 33714 4 (by decide +kernel)
theorem mass42_2 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33434 60 :=
  (MassTree.append (MassTree.append (MassTree.append mass42_2_120 (MassTree.append mass42_2_124 mass42_2_128)) (MassTree.append (MassTree.append mass42_2_132 mass42_2_136) (MassTree.append mass42_2_140 mass42_2_144))) (MassTree.append (MassTree.append (MassTree.append mass42_2_148 mass42_2_152) (MassTree.append mass42_2_156 mass42_2_160)) (MassTree.append (MassTree.append mass42_2_164 mass42_2_168) (MassTree.append mass42_2_172 mass42_2_176))))
end Inaba13.Fast
