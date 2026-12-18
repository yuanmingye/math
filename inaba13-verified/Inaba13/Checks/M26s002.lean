import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R828
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass26_2_224 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7329 7 := .batch 7329 7 (by decide +kernel)
theorem mass26_2_231 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7350 7 := .batch 7350 7 (by decide +kernel)
theorem mass26_2_238 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7371 7 := .batch 7371 7 (by decide +kernel)
theorem mass26_2_245 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7392 7 := .batch 7392 7 (by decide +kernel)
theorem mass26_2_252 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7413 7 := .batch 7413 7 (by decide +kernel)
theorem mass26_2_259 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7434 7 := .batch 7434 7 (by decide +kernel)
theorem mass26_2_266 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7455 7 := .batch 7455 7 (by decide +kernel)
theorem mass26_2_273 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7476 5 := .batch 7476 5 (by decide +kernel)
theorem mass26_2 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 7329 54 :=
  (MassTree.append (MassTree.append (MassTree.append mass26_2_224 mass26_2_231) (MassTree.append mass26_2_238 mass26_2_245)) (MassTree.append (MassTree.append mass26_2_252 mass26_2_259) (MassTree.append mass26_2_266 mass26_2_273)))
end Inaba13.Fast
