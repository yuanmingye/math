import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R651
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass31_2_288 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14210 9 := .batch 14210 9 (by decide +kernel)
theorem mass31_2_297 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14255 9 := .batch 14255 9 (by decide +kernel)
theorem mass31_2_306 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14300 9 := .batch 14300 9 (by decide +kernel)
theorem mass31_2_315 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14345 9 := .batch 14345 9 (by decide +kernel)
theorem mass31_2_324 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14390 9 := .batch 14390 9 (by decide +kernel)
theorem mass31_2_333 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14435 9 := .batch 14435 9 (by decide +kernel)
theorem mass31_2_342 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14480 9 := .batch 14480 9 (by decide +kernel)
theorem mass31_2_351 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14525 9 := .batch 14525 9 (by decide +kernel)
theorem mass31_2_360 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14570 5 := .batch 14570 5 (by decide +kernel)
theorem mass31_2 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14210 77 :=
  (MassTree.append (MassTree.append (MassTree.append mass31_2_288 mass31_2_297) (MassTree.append mass31_2_306 mass31_2_315)) (MassTree.append (MassTree.append mass31_2_324 mass31_2_333) (MassTree.append mass31_2_342 (MassTree.append mass31_2_351 mass31_2_360))))
end Inaba13.Fast
