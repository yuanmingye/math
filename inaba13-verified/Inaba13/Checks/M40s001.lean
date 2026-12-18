import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1382
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass40_1_68 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29526 4 := .batch 29526 4 (by decide +kernel)
theorem mass40_1_72 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29546 4 := .batch 29546 4 (by decide +kernel)
theorem mass40_1_76 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29566 4 := .batch 29566 4 (by decide +kernel)
theorem mass40_1_80 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29586 4 := .batch 29586 4 (by decide +kernel)
theorem mass40_1_84 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29606 4 := .batch 29606 4 (by decide +kernel)
theorem mass40_1_88 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29626 4 := .batch 29626 4 (by decide +kernel)
theorem mass40_1_92 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29646 4 := .batch 29646 4 (by decide +kernel)
theorem mass40_1_96 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29666 4 := .batch 29666 4 (by decide +kernel)
theorem mass40_1_100 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29686 4 := .batch 29686 4 (by decide +kernel)
theorem mass40_1_104 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29706 4 := .batch 29706 4 (by decide +kernel)
theorem mass40_1_108 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29726 4 := .batch 29726 4 (by decide +kernel)
theorem mass40_1_112 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29746 4 := .batch 29746 4 (by decide +kernel)
theorem mass40_1_116 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29766 4 := .batch 29766 4 (by decide +kernel)
theorem mass40_1_120 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29786 4 := .batch 29786 4 (by decide +kernel)
theorem mass40_1_124 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29806 4 := .batch 29806 4 (by decide +kernel)
theorem mass40_1_128 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29826 4 := .batch 29826 4 (by decide +kernel)
theorem mass40_1_132 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29846 4 := .batch 29846 4 (by decide +kernel)
theorem mass40_1 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29526 68 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass40_1_68 mass40_1_72) (MassTree.append mass40_1_76 mass40_1_80)) (MassTree.append (MassTree.append mass40_1_84 mass40_1_88) (MassTree.append mass40_1_92 mass40_1_96))) (MassTree.append (MassTree.append (MassTree.append mass40_1_100 mass40_1_104) (MassTree.append mass40_1_108 mass40_1_112)) (MassTree.append (MassTree.append mass40_1_116 mass40_1_120) (MassTree.append mass40_1_124 (MassTree.append mass40_1_128 mass40_1_132)))))
end Inaba13.Fast
