import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R651
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass31_0_0 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 12770 9 := .batch 12770 9 (by decide +kernel)
theorem mass31_0_9 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 12815 9 := .batch 12815 9 (by decide +kernel)
theorem mass31_0_18 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 12860 9 := .batch 12860 9 (by decide +kernel)
theorem mass31_0_27 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 12905 9 := .batch 12905 9 (by decide +kernel)
theorem mass31_0_36 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 12950 9 := .batch 12950 9 (by decide +kernel)
theorem mass31_0_45 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 12995 9 := .batch 12995 9 (by decide +kernel)
theorem mass31_0_54 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13040 9 := .batch 13040 9 (by decide +kernel)
theorem mass31_0_63 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13085 9 := .batch 13085 9 (by decide +kernel)
theorem mass31_0_72 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13130 9 := .batch 13130 9 (by decide +kernel)
theorem mass31_0_81 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13175 9 := .batch 13175 9 (by decide +kernel)
theorem mass31_0_90 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13220 9 := .batch 13220 9 (by decide +kernel)
theorem mass31_0_99 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13265 9 := .batch 13265 9 (by decide +kernel)
theorem mass31_0_108 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13310 9 := .batch 13310 9 (by decide +kernel)
theorem mass31_0_117 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13355 9 := .batch 13355 9 (by decide +kernel)
theorem mass31_0_126 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13400 9 := .batch 13400 9 (by decide +kernel)
theorem mass31_0_135 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13445 9 := .batch 13445 9 (by decide +kernel)
theorem mass31_0 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 12770 144 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass31_0_0 mass31_0_9) (MassTree.append mass31_0_18 mass31_0_27)) (MassTree.append (MassTree.append mass31_0_36 mass31_0_45) (MassTree.append mass31_0_54 mass31_0_63))) (MassTree.append (MassTree.append (MassTree.append mass31_0_72 mass31_0_81) (MassTree.append mass31_0_90 mass31_0_99)) (MassTree.append (MassTree.append mass31_0_108 mass31_0_117) (MassTree.append mass31_0_126 mass31_0_135))))
end Inaba13.Fast
