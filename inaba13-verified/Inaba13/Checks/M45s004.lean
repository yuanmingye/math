import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1788
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass45_4_204 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39326 3 := .batch 39326 3 (by decide +kernel)
theorem mass45_4_207 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39341 3 := .batch 39341 3 (by decide +kernel)
theorem mass45_4_210 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39356 3 := .batch 39356 3 (by decide +kernel)
theorem mass45_4_213 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39371 3 := .batch 39371 3 (by decide +kernel)
theorem mass45_4_216 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39386 3 := .batch 39386 3 (by decide +kernel)
theorem mass45_4_219 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39401 3 := .batch 39401 3 (by decide +kernel)
theorem mass45_4_222 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39416 3 := .batch 39416 3 (by decide +kernel)
theorem mass45_4_225 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39431 3 := .batch 39431 3 (by decide +kernel)
theorem mass45_4_228 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39446 3 := .batch 39446 3 (by decide +kernel)
theorem mass45_4_231 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39461 3 := .batch 39461 3 (by decide +kernel)
theorem mass45_4_234 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39476 3 := .batch 39476 3 (by decide +kernel)
theorem mass45_4_237 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39491 3 := .batch 39491 3 (by decide +kernel)
theorem mass45_4_240 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39506 3 := .batch 39506 3 (by decide +kernel)
theorem mass45_4_243 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39521 3 := .batch 39521 3 (by decide +kernel)
theorem mass45_4_246 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39536 3 := .batch 39536 3 (by decide +kernel)
theorem mass45_4_249 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39551 3 := .batch 39551 3 (by decide +kernel)
theorem mass45_4_252 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39566 3 := .batch 39566 3 (by decide +kernel)
theorem mass45_4 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39326 51 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass45_4_204 mass45_4_207) (MassTree.append mass45_4_210 mass45_4_213)) (MassTree.append (MassTree.append mass45_4_216 mass45_4_219) (MassTree.append mass45_4_222 mass45_4_225))) (MassTree.append (MassTree.append (MassTree.append mass45_4_228 mass45_4_231) (MassTree.append mass45_4_234 mass45_4_237)) (MassTree.append (MassTree.append mass45_4_240 mass45_4_243) (MassTree.append mass45_4_246 (MassTree.append mass45_4_249 mass45_4_252)))))
end Inaba13.Fast
