import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R651
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass31_1_144 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13490 9 := .batch 13490 9 (by decide +kernel)
theorem mass31_1_153 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13535 9 := .batch 13535 9 (by decide +kernel)
theorem mass31_1_162 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13580 9 := .batch 13580 9 (by decide +kernel)
theorem mass31_1_171 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13625 9 := .batch 13625 9 (by decide +kernel)
theorem mass31_1_180 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13670 9 := .batch 13670 9 (by decide +kernel)
theorem mass31_1_189 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13715 9 := .batch 13715 9 (by decide +kernel)
theorem mass31_1_198 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13760 9 := .batch 13760 9 (by decide +kernel)
theorem mass31_1_207 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13805 9 := .batch 13805 9 (by decide +kernel)
theorem mass31_1_216 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13850 9 := .batch 13850 9 (by decide +kernel)
theorem mass31_1_225 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13895 9 := .batch 13895 9 (by decide +kernel)
theorem mass31_1_234 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13940 9 := .batch 13940 9 (by decide +kernel)
theorem mass31_1_243 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13985 9 := .batch 13985 9 (by decide +kernel)
theorem mass31_1_252 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14030 9 := .batch 14030 9 (by decide +kernel)
theorem mass31_1_261 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14075 9 := .batch 14075 9 (by decide +kernel)
theorem mass31_1_270 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14120 9 := .batch 14120 9 (by decide +kernel)
theorem mass31_1_279 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 14165 9 := .batch 14165 9 (by decide +kernel)
theorem mass31_1 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 13490 144 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass31_1_144 mass31_1_153) (MassTree.append mass31_1_162 mass31_1_171)) (MassTree.append (MassTree.append mass31_1_180 mass31_1_189) (MassTree.append mass31_1_198 mass31_1_207))) (MassTree.append (MassTree.append (MassTree.append mass31_1_216 mass31_1_225) (MassTree.append mass31_1_234 mass31_1_243)) (MassTree.append (MassTree.append mass31_1_252 mass31_1_261) (MassTree.append mass31_1_270 mass31_1_279))))
end Inaba13.Fast
