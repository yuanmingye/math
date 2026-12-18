import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1219
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass38_0_0 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25538 5 := .batch 25538 5 (by decide +kernel)
theorem mass38_0_5 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25563 5 := .batch 25563 5 (by decide +kernel)
theorem mass38_0_10 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25588 5 := .batch 25588 5 (by decide +kernel)
theorem mass38_0_15 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25613 5 := .batch 25613 5 (by decide +kernel)
theorem mass38_0_20 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25638 5 := .batch 25638 5 (by decide +kernel)
theorem mass38_0_25 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25663 5 := .batch 25663 5 (by decide +kernel)
theorem mass38_0_30 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25688 5 := .batch 25688 5 (by decide +kernel)
theorem mass38_0_35 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25713 5 := .batch 25713 5 (by decide +kernel)
theorem mass38_0_40 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25738 5 := .batch 25738 5 (by decide +kernel)
theorem mass38_0_45 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25763 5 := .batch 25763 5 (by decide +kernel)
theorem mass38_0_50 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25788 5 := .batch 25788 5 (by decide +kernel)
theorem mass38_0_55 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25813 5 := .batch 25813 5 (by decide +kernel)
theorem mass38_0_60 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25838 5 := .batch 25838 5 (by decide +kernel)
theorem mass38_0_65 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25863 5 := .batch 25863 5 (by decide +kernel)
theorem mass38_0_70 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25888 5 := .batch 25888 5 (by decide +kernel)
theorem mass38_0 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25538 75 :=
  (MassTree.append (MassTree.append (MassTree.append mass38_0_0 (MassTree.append mass38_0_5 mass38_0_10)) (MassTree.append (MassTree.append mass38_0_15 mass38_0_20) (MassTree.append mass38_0_25 mass38_0_30))) (MassTree.append (MassTree.append (MassTree.append mass38_0_35 mass38_0_40) (MassTree.append mass38_0_45 mass38_0_50)) (MassTree.append (MassTree.append mass38_0_55 mass38_0_60) (MassTree.append mass38_0_65 mass38_0_70))))
end Inaba13.Fast
