import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1707
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass44_1_54 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36752 3 := .batch 36752 3 (by decide +kernel)
theorem mass44_1_57 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36767 3 := .batch 36767 3 (by decide +kernel)
theorem mass44_1_60 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36782 3 := .batch 36782 3 (by decide +kernel)
theorem mass44_1_63 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36797 3 := .batch 36797 3 (by decide +kernel)
theorem mass44_1_66 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36812 3 := .batch 36812 3 (by decide +kernel)
theorem mass44_1_69 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36827 3 := .batch 36827 3 (by decide +kernel)
theorem mass44_1_72 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36842 3 := .batch 36842 3 (by decide +kernel)
theorem mass44_1_75 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36857 3 := .batch 36857 3 (by decide +kernel)
theorem mass44_1_78 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36872 3 := .batch 36872 3 (by decide +kernel)
theorem mass44_1_81 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36887 3 := .batch 36887 3 (by decide +kernel)
theorem mass44_1_84 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36902 3 := .batch 36902 3 (by decide +kernel)
theorem mass44_1_87 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36917 3 := .batch 36917 3 (by decide +kernel)
theorem mass44_1_90 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36932 3 := .batch 36932 3 (by decide +kernel)
theorem mass44_1_93 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36947 3 := .batch 36947 3 (by decide +kernel)
theorem mass44_1_96 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36962 3 := .batch 36962 3 (by decide +kernel)
theorem mass44_1_99 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36977 3 := .batch 36977 3 (by decide +kernel)
theorem mass44_1_102 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36992 3 := .batch 36992 3 (by decide +kernel)
theorem mass44_1_105 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37007 3 := .batch 37007 3 (by decide +kernel)
theorem mass44_1 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36752 54 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass44_1_54 mass44_1_57) (MassTree.append mass44_1_60 mass44_1_63)) (MassTree.append (MassTree.append mass44_1_66 mass44_1_69) (MassTree.append mass44_1_72 (MassTree.append mass44_1_75 mass44_1_78)))) (MassTree.append (MassTree.append (MassTree.append mass44_1_81 mass44_1_84) (MassTree.append mass44_1_87 mass44_1_90)) (MassTree.append (MassTree.append mass44_1_93 mass44_1_96) (MassTree.append mass44_1_99 (MassTree.append mass44_1_102 mass44_1_105)))))
end Inaba13.Fast
