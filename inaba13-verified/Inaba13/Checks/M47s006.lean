import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1951
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass47_6_288 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43394 3 := .batch 43394 3 (by decide +kernel)
theorem mass47_6_291 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43409 3 := .batch 43409 3 (by decide +kernel)
theorem mass47_6_294 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43424 3 := .batch 43424 3 (by decide +kernel)
theorem mass47_6_297 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43439 3 := .batch 43439 3 (by decide +kernel)
theorem mass47_6_300 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43454 3 := .batch 43454 3 (by decide +kernel)
theorem mass47_6_303 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43469 3 := .batch 43469 3 (by decide +kernel)
theorem mass47_6_306 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43484 3 := .batch 43484 3 (by decide +kernel)
theorem mass47_6_309 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43499 3 := .batch 43499 3 (by decide +kernel)
theorem mass47_6_312 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43514 3 := .batch 43514 3 (by decide +kernel)
theorem mass47_6_315 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43529 3 := .batch 43529 3 (by decide +kernel)
theorem mass47_6_318 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43544 3 := .batch 43544 3 (by decide +kernel)
theorem mass47_6_321 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43559 3 := .batch 43559 3 (by decide +kernel)
theorem mass47_6_324 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43574 3 := .batch 43574 3 (by decide +kernel)
theorem mass47_6_327 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43589 3 := .batch 43589 3 (by decide +kernel)
theorem mass47_6_330 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43604 3 := .batch 43604 3 (by decide +kernel)
theorem mass47_6_333 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43619 3 := .batch 43619 3 (by decide +kernel)
theorem mass47_6 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43394 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass47_6_288 mass47_6_291) (MassTree.append mass47_6_294 mass47_6_297)) (MassTree.append (MassTree.append mass47_6_300 mass47_6_303) (MassTree.append mass47_6_306 mass47_6_309))) (MassTree.append (MassTree.append (MassTree.append mass47_6_312 mass47_6_315) (MassTree.append mass47_6_318 mass47_6_321)) (MassTree.append (MassTree.append mass47_6_324 mass47_6_327) (MassTree.append mass47_6_330 mass47_6_333))))
end Inaba13.Fast
