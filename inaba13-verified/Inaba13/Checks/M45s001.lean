import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1788
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass45_1_51 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38561 3 := .batch 38561 3 (by decide +kernel)
theorem mass45_1_54 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38576 3 := .batch 38576 3 (by decide +kernel)
theorem mass45_1_57 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38591 3 := .batch 38591 3 (by decide +kernel)
theorem mass45_1_60 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38606 3 := .batch 38606 3 (by decide +kernel)
theorem mass45_1_63 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38621 3 := .batch 38621 3 (by decide +kernel)
theorem mass45_1_66 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38636 3 := .batch 38636 3 (by decide +kernel)
theorem mass45_1_69 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38651 3 := .batch 38651 3 (by decide +kernel)
theorem mass45_1_72 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38666 3 := .batch 38666 3 (by decide +kernel)
theorem mass45_1_75 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38681 3 := .batch 38681 3 (by decide +kernel)
theorem mass45_1_78 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38696 3 := .batch 38696 3 (by decide +kernel)
theorem mass45_1_81 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38711 3 := .batch 38711 3 (by decide +kernel)
theorem mass45_1_84 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38726 3 := .batch 38726 3 (by decide +kernel)
theorem mass45_1_87 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38741 3 := .batch 38741 3 (by decide +kernel)
theorem mass45_1_90 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38756 3 := .batch 38756 3 (by decide +kernel)
theorem mass45_1_93 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38771 3 := .batch 38771 3 (by decide +kernel)
theorem mass45_1_96 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38786 3 := .batch 38786 3 (by decide +kernel)
theorem mass45_1_99 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38801 3 := .batch 38801 3 (by decide +kernel)
theorem mass45_1 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38561 51 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass45_1_51 mass45_1_54) (MassTree.append mass45_1_57 mass45_1_60)) (MassTree.append (MassTree.append mass45_1_63 mass45_1_66) (MassTree.append mass45_1_69 mass45_1_72))) (MassTree.append (MassTree.append (MassTree.append mass45_1_75 mass45_1_78) (MassTree.append mass45_1_81 mass45_1_84)) (MassTree.append (MassTree.append mass45_1_87 mass45_1_90) (MassTree.append mass45_1_93 (MassTree.append mass45_1_96 mass45_1_99)))))
end Inaba13.Fast
