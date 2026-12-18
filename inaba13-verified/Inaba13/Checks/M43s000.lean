import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1626
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass43_0_0 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34658 3 := .batch 34658 3 (by decide +kernel)
theorem mass43_0_3 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34673 3 := .batch 34673 3 (by decide +kernel)
theorem mass43_0_6 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34688 3 := .batch 34688 3 (by decide +kernel)
theorem mass43_0_9 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34703 3 := .batch 34703 3 (by decide +kernel)
theorem mass43_0_12 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34718 3 := .batch 34718 3 (by decide +kernel)
theorem mass43_0_15 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34733 3 := .batch 34733 3 (by decide +kernel)
theorem mass43_0_18 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34748 3 := .batch 34748 3 (by decide +kernel)
theorem mass43_0_21 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34763 3 := .batch 34763 3 (by decide +kernel)
theorem mass43_0_24 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34778 3 := .batch 34778 3 (by decide +kernel)
theorem mass43_0_27 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34793 3 := .batch 34793 3 (by decide +kernel)
theorem mass43_0_30 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34808 3 := .batch 34808 3 (by decide +kernel)
theorem mass43_0_33 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34823 3 := .batch 34823 3 (by decide +kernel)
theorem mass43_0_36 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34838 3 := .batch 34838 3 (by decide +kernel)
theorem mass43_0_39 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34853 3 := .batch 34853 3 (by decide +kernel)
theorem mass43_0_42 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34868 3 := .batch 34868 3 (by decide +kernel)
theorem mass43_0_45 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34883 3 := .batch 34883 3 (by decide +kernel)
theorem mass43_0_48 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34898 3 := .batch 34898 3 (by decide +kernel)
theorem mass43_0_51 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34913 3 := .batch 34913 3 (by decide +kernel)
theorem mass43_0_54 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34928 3 := .batch 34928 3 (by decide +kernel)
theorem mass43_0 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34658 57 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass43_0_0 mass43_0_3) (MassTree.append mass43_0_6 mass43_0_9)) (MassTree.append (MassTree.append mass43_0_12 mass43_0_15) (MassTree.append mass43_0_18 (MassTree.append mass43_0_21 mass43_0_24)))) (MassTree.append (MassTree.append (MassTree.append mass43_0_27 mass43_0_30) (MassTree.append mass43_0_33 (MassTree.append mass43_0_36 mass43_0_39))) (MassTree.append (MassTree.append mass43_0_42 mass43_0_45) (MassTree.append mass43_0_48 (MassTree.append mass43_0_51 mass43_0_54)))))
end Inaba13.Fast
