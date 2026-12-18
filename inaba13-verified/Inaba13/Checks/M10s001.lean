import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R619
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass10_1_150 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2620 10 := .batch 2620 10 (by decide +kernel)
theorem mass10_1_160 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2630 10 := .batch 2630 10 (by decide +kernel)
theorem mass10_1_170 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2640 10 := .batch 2640 10 (by decide +kernel)
theorem mass10_1_180 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2650 10 := .batch 2650 10 (by decide +kernel)
theorem mass10_1_190 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2660 10 := .batch 2660 10 (by decide +kernel)
theorem mass10_1_200 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2670 10 := .batch 2670 10 (by decide +kernel)
theorem mass10_1_210 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2680 10 := .batch 2680 10 (by decide +kernel)
theorem mass10_1_220 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2690 10 := .batch 2690 10 (by decide +kernel)
theorem mass10_1_230 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2700 10 := .batch 2700 10 (by decide +kernel)
theorem mass10_1_240 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2710 10 := .batch 2710 10 (by decide +kernel)
theorem mass10_1_250 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2720 10 := .batch 2720 10 (by decide +kernel)
theorem mass10_1_260 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2730 10 := .batch 2730 10 (by decide +kernel)
theorem mass10_1_270 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2740 10 := .batch 2740 10 (by decide +kernel)
theorem mass10_1_280 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2750 10 := .batch 2750 10 (by decide +kernel)
theorem mass10_1_290 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2760 10 := .batch 2760 10 (by decide +kernel)
theorem mass10_1 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2620 150 :=
  (MassTree.append (MassTree.append (MassTree.append mass10_1_150 (MassTree.append mass10_1_160 mass10_1_170)) (MassTree.append (MassTree.append mass10_1_180 mass10_1_190) (MassTree.append mass10_1_200 mass10_1_210))) (MassTree.append (MassTree.append (MassTree.append mass10_1_220 mass10_1_230) (MassTree.append mass10_1_240 mass10_1_250)) (MassTree.append (MassTree.append mass10_1_260 mass10_1_270) (MassTree.append mass10_1_280 mass10_1_290))))
end Inaba13.Fast
