import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R813
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass33_0_0 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16418 7 := .batch 16418 7 (by decide +kernel)
theorem mass33_0_7 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16453 7 := .batch 16453 7 (by decide +kernel)
theorem mass33_0_14 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16488 7 := .batch 16488 7 (by decide +kernel)
theorem mass33_0_21 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16523 7 := .batch 16523 7 (by decide +kernel)
theorem mass33_0_28 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16558 7 := .batch 16558 7 (by decide +kernel)
theorem mass33_0_35 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16593 7 := .batch 16593 7 (by decide +kernel)
theorem mass33_0_42 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16628 7 := .batch 16628 7 (by decide +kernel)
theorem mass33_0_49 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16663 7 := .batch 16663 7 (by decide +kernel)
theorem mass33_0_56 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16698 7 := .batch 16698 7 (by decide +kernel)
theorem mass33_0_63 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16733 7 := .batch 16733 7 (by decide +kernel)
theorem mass33_0_70 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16768 7 := .batch 16768 7 (by decide +kernel)
theorem mass33_0_77 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16803 7 := .batch 16803 7 (by decide +kernel)
theorem mass33_0_84 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16838 7 := .batch 16838 7 (by decide +kernel)
theorem mass33_0_91 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16873 7 := .batch 16873 7 (by decide +kernel)
theorem mass33_0_98 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16908 7 := .batch 16908 7 (by decide +kernel)
theorem mass33_0_105 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16943 7 := .batch 16943 7 (by decide +kernel)
theorem mass33_0 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16418 112 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass33_0_0 mass33_0_7) (MassTree.append mass33_0_14 mass33_0_21)) (MassTree.append (MassTree.append mass33_0_28 mass33_0_35) (MassTree.append mass33_0_42 mass33_0_49))) (MassTree.append (MassTree.append (MassTree.append mass33_0_56 mass33_0_63) (MassTree.append mass33_0_70 mass33_0_77)) (MassTree.append (MassTree.append mass33_0_84 mass33_0_91) (MassTree.append mass33_0_98 mass33_0_105))))
end Inaba13.Fast
