import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R828
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass26_1_112 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6993 7 := .batch 6993 7 (by decide +kernel)
theorem mass26_1_119 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7014 7 := .batch 7014 7 (by decide +kernel)
theorem mass26_1_126 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7035 7 := .batch 7035 7 (by decide +kernel)
theorem mass26_1_133 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7056 7 := .batch 7056 7 (by decide +kernel)
theorem mass26_1_140 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7077 7 := .batch 7077 7 (by decide +kernel)
theorem mass26_1_147 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7098 7 := .batch 7098 7 (by decide +kernel)
theorem mass26_1_154 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7119 7 := .batch 7119 7 (by decide +kernel)
theorem mass26_1_161 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7140 7 := .batch 7140 7 (by decide +kernel)
theorem mass26_1_168 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7161 7 := .batch 7161 7 (by decide +kernel)
theorem mass26_1_175 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7182 7 := .batch 7182 7 (by decide +kernel)
theorem mass26_1_182 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7203 7 := .batch 7203 7 (by decide +kernel)
theorem mass26_1_189 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7224 7 := .batch 7224 7 (by decide +kernel)
theorem mass26_1_196 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7245 7 := .batch 7245 7 (by decide +kernel)
theorem mass26_1_203 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7266 7 := .batch 7266 7 (by decide +kernel)
theorem mass26_1_210 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7287 7 := .batch 7287 7 (by decide +kernel)
theorem mass26_1_217 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7308 7 := .batch 7308 7 (by decide +kernel)
theorem mass26_1 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6993 112 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass26_1_112 mass26_1_119) (MassTree.append mass26_1_126 mass26_1_133)) (MassTree.append (MassTree.append mass26_1_140 mass26_1_147) (MassTree.append mass26_1_154 mass26_1_161))) (MassTree.append (MassTree.append (MassTree.append mass26_1_168 mass26_1_175) (MassTree.append mass26_1_182 mass26_1_189)) (MassTree.append (MassTree.append mass26_1_196 mass26_1_203) (MassTree.append mass26_1_210 mass26_1_217))))
end Inaba13.Fast
