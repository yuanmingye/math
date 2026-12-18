import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1057
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass36_1_85 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22315 5 := .batch 22315 5 (by decide +kernel)
theorem mass36_1_90 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22340 5 := .batch 22340 5 (by decide +kernel)
theorem mass36_1_95 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22365 5 := .batch 22365 5 (by decide +kernel)
theorem mass36_1_100 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22390 5 := .batch 22390 5 (by decide +kernel)
theorem mass36_1_105 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22415 5 := .batch 22415 5 (by decide +kernel)
theorem mass36_1_110 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22440 5 := .batch 22440 5 (by decide +kernel)
theorem mass36_1_115 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22465 5 := .batch 22465 5 (by decide +kernel)
theorem mass36_1_120 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22490 5 := .batch 22490 5 (by decide +kernel)
theorem mass36_1_125 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22515 5 := .batch 22515 5 (by decide +kernel)
theorem mass36_1_130 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22540 5 := .batch 22540 5 (by decide +kernel)
theorem mass36_1_135 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22565 5 := .batch 22565 5 (by decide +kernel)
theorem mass36_1_140 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22590 5 := .batch 22590 5 (by decide +kernel)
theorem mass36_1_145 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22615 5 := .batch 22615 5 (by decide +kernel)
theorem mass36_1_150 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22640 5 := .batch 22640 5 (by decide +kernel)
theorem mass36_1_155 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22665 5 := .batch 22665 5 (by decide +kernel)
theorem mass36_1_160 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22690 5 := .batch 22690 5 (by decide +kernel)
theorem mass36_1_165 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22715 5 := .batch 22715 5 (by decide +kernel)
theorem mass36_1 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22315 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass36_1_85 mass36_1_90) (MassTree.append mass36_1_95 mass36_1_100)) (MassTree.append (MassTree.append mass36_1_105 mass36_1_110) (MassTree.append mass36_1_115 mass36_1_120))) (MassTree.append (MassTree.append (MassTree.append mass36_1_125 mass36_1_130) (MassTree.append mass36_1_135 mass36_1_140)) (MassTree.append (MassTree.append mass36_1_145 mass36_1_150) (MassTree.append mass36_1_155 (MassTree.append mass36_1_160 mass36_1_165)))))
end Inaba13.Fast
