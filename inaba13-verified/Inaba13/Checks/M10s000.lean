import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R619
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass10_0_0 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2470 10 := .batch 2470 10 (by decide +kernel)
theorem mass10_0_10 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2480 10 := .batch 2480 10 (by decide +kernel)
theorem mass10_0_20 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2490 10 := .batch 2490 10 (by decide +kernel)
theorem mass10_0_30 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2500 10 := .batch 2500 10 (by decide +kernel)
theorem mass10_0_40 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2510 10 := .batch 2510 10 (by decide +kernel)
theorem mass10_0_50 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2520 10 := .batch 2520 10 (by decide +kernel)
theorem mass10_0_60 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2530 10 := .batch 2530 10 (by decide +kernel)
theorem mass10_0_70 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2540 10 := .batch 2540 10 (by decide +kernel)
theorem mass10_0_80 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2550 10 := .batch 2550 10 (by decide +kernel)
theorem mass10_0_90 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2560 10 := .batch 2560 10 (by decide +kernel)
theorem mass10_0_100 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2570 10 := .batch 2570 10 (by decide +kernel)
theorem mass10_0_110 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2580 10 := .batch 2580 10 (by decide +kernel)
theorem mass10_0_120 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2590 10 := .batch 2590 10 (by decide +kernel)
theorem mass10_0_130 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2600 10 := .batch 2600 10 (by decide +kernel)
theorem mass10_0_140 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2610 10 := .batch 2610 10 (by decide +kernel)
theorem mass10_0 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2470 150 :=
  (MassTree.append (MassTree.append (MassTree.append mass10_0_0 (MassTree.append mass10_0_10 mass10_0_20)) (MassTree.append (MassTree.append mass10_0_30 mass10_0_40) (MassTree.append mass10_0_50 mass10_0_60))) (MassTree.append (MassTree.append (MassTree.append mass10_0_70 mass10_0_80) (MassTree.append mass10_0_90 mass10_0_100)) (MassTree.append (MassTree.append mass10_0_110 mass10_0_120) (MassTree.append mass10_0_130 mass10_0_140))))
end Inaba13.Fast
