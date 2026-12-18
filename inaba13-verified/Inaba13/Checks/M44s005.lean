import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1707
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass44_5_270 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37832 3 := .batch 37832 3 (by decide +kernel)
theorem mass44_5_273 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37847 3 := .batch 37847 3 (by decide +kernel)
theorem mass44_5_276 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37862 3 := .batch 37862 3 (by decide +kernel)
theorem mass44_5_279 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37877 3 := .batch 37877 3 (by decide +kernel)
theorem mass44_5_282 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37892 3 := .batch 37892 3 (by decide +kernel)
theorem mass44_5_285 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37907 3 := .batch 37907 3 (by decide +kernel)
theorem mass44_5_288 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37922 3 := .batch 37922 3 (by decide +kernel)
theorem mass44_5_291 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37937 3 := .batch 37937 3 (by decide +kernel)
theorem mass44_5_294 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37952 3 := .batch 37952 3 (by decide +kernel)
theorem mass44_5_297 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37967 3 := .batch 37967 3 (by decide +kernel)
theorem mass44_5_300 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37982 3 := .batch 37982 3 (by decide +kernel)
theorem mass44_5_303 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37997 3 := .batch 37997 3 (by decide +kernel)
theorem mass44_5_306 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38012 3 := .batch 38012 3 (by decide +kernel)
theorem mass44_5_309 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38027 3 := .batch 38027 3 (by decide +kernel)
theorem mass44_5_312 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38042 3 := .batch 38042 3 (by decide +kernel)
theorem mass44_5_315 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38057 3 := .batch 38057 3 (by decide +kernel)
theorem mass44_5_318 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38072 3 := .batch 38072 3 (by decide +kernel)
theorem mass44_5_321 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38087 3 := .batch 38087 3 (by decide +kernel)
theorem mass44_5 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37832 54 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass44_5_270 mass44_5_273) (MassTree.append mass44_5_276 mass44_5_279)) (MassTree.append (MassTree.append mass44_5_282 mass44_5_285) (MassTree.append mass44_5_288 (MassTree.append mass44_5_291 mass44_5_294)))) (MassTree.append (MassTree.append (MassTree.append mass44_5_297 mass44_5_300) (MassTree.append mass44_5_303 mass44_5_306)) (MassTree.append (MassTree.append mass44_5_309 mass44_5_312) (MassTree.append mass44_5_315 (MassTree.append mass44_5_318 mass44_5_321)))))
end Inaba13.Fast
