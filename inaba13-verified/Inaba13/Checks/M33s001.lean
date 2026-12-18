import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R813
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass33_1_112 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16978 7 := .batch 16978 7 (by decide +kernel)
theorem mass33_1_119 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17013 7 := .batch 17013 7 (by decide +kernel)
theorem mass33_1_126 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17048 7 := .batch 17048 7 (by decide +kernel)
theorem mass33_1_133 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17083 7 := .batch 17083 7 (by decide +kernel)
theorem mass33_1_140 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17118 7 := .batch 17118 7 (by decide +kernel)
theorem mass33_1_147 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17153 7 := .batch 17153 7 (by decide +kernel)
theorem mass33_1_154 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17188 7 := .batch 17188 7 (by decide +kernel)
theorem mass33_1_161 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17223 7 := .batch 17223 7 (by decide +kernel)
theorem mass33_1_168 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17258 7 := .batch 17258 7 (by decide +kernel)
theorem mass33_1_175 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17293 7 := .batch 17293 7 (by decide +kernel)
theorem mass33_1_182 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17328 7 := .batch 17328 7 (by decide +kernel)
theorem mass33_1_189 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17363 7 := .batch 17363 7 (by decide +kernel)
theorem mass33_1_196 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17398 7 := .batch 17398 7 (by decide +kernel)
theorem mass33_1_203 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17433 7 := .batch 17433 7 (by decide +kernel)
theorem mass33_1_210 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17468 7 := .batch 17468 7 (by decide +kernel)
theorem mass33_1_217 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17503 7 := .batch 17503 7 (by decide +kernel)
theorem mass33_1 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16978 112 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass33_1_112 mass33_1_119) (MassTree.append mass33_1_126 mass33_1_133)) (MassTree.append (MassTree.append mass33_1_140 mass33_1_147) (MassTree.append mass33_1_154 mass33_1_161))) (MassTree.append (MassTree.append (MassTree.append mass33_1_168 mass33_1_175) (MassTree.append mass33_1_182 mass33_1_189)) (MassTree.append (MassTree.append mass33_1_196 mass33_1_203) (MassTree.append mass33_1_210 mass33_1_217))))
end Inaba13.Fast
