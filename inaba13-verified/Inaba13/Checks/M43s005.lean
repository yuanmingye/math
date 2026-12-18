import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1626
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass43_5_285 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36083 3 := .batch 36083 3 (by decide +kernel)
theorem mass43_5_288 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36098 3 := .batch 36098 3 (by decide +kernel)
theorem mass43_5_291 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36113 3 := .batch 36113 3 (by decide +kernel)
theorem mass43_5_294 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36128 3 := .batch 36128 3 (by decide +kernel)
theorem mass43_5_297 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36143 3 := .batch 36143 3 (by decide +kernel)
theorem mass43_5_300 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36158 3 := .batch 36158 3 (by decide +kernel)
theorem mass43_5_303 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36173 3 := .batch 36173 3 (by decide +kernel)
theorem mass43_5_306 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36188 3 := .batch 36188 3 (by decide +kernel)
theorem mass43_5_309 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36203 3 := .batch 36203 3 (by decide +kernel)
theorem mass43_5_312 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36218 3 := .batch 36218 3 (by decide +kernel)
theorem mass43_5_315 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36233 3 := .batch 36233 3 (by decide +kernel)
theorem mass43_5_318 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36248 3 := .batch 36248 3 (by decide +kernel)
theorem mass43_5_321 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36263 3 := .batch 36263 3 (by decide +kernel)
theorem mass43_5_324 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36278 3 := .batch 36278 3 (by decide +kernel)
theorem mass43_5_327 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36293 3 := .batch 36293 3 (by decide +kernel)
theorem mass43_5_330 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36308 3 := .batch 36308 3 (by decide +kernel)
theorem mass43_5_333 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36323 3 := .batch 36323 3 (by decide +kernel)
theorem mass43_5_336 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36338 3 := .batch 36338 3 (by decide +kernel)
theorem mass43_5_339 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36353 3 := .batch 36353 3 (by decide +kernel)
theorem mass43_5 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36083 57 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass43_5_285 mass43_5_288) (MassTree.append mass43_5_291 mass43_5_294)) (MassTree.append (MassTree.append mass43_5_297 mass43_5_300) (MassTree.append mass43_5_303 (MassTree.append mass43_5_306 mass43_5_309)))) (MassTree.append (MassTree.append (MassTree.append mass43_5_312 mass43_5_315) (MassTree.append mass43_5_318 (MassTree.append mass43_5_321 mass43_5_324))) (MassTree.append (MassTree.append mass43_5_327 mass43_5_330) (MassTree.append mass43_5_333 (MassTree.append mass43_5_336 mass43_5_339)))))
end Inaba13.Fast
