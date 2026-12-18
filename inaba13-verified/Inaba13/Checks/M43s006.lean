import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1626
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass43_6_342 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36368 3 := .batch 36368 3 (by decide +kernel)
theorem mass43_6_345 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36383 3 := .batch 36383 3 (by decide +kernel)
theorem mass43_6_348 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36398 3 := .batch 36398 3 (by decide +kernel)
theorem mass43_6_351 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36413 3 := .batch 36413 3 (by decide +kernel)
theorem mass43_6_354 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36428 3 := .batch 36428 3 (by decide +kernel)
theorem mass43_6_357 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36443 3 := .batch 36443 3 (by decide +kernel)
theorem mass43_6_360 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36458 3 := .batch 36458 3 (by decide +kernel)
theorem mass43_6_363 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36473 2 := .batch 36473 2 (by decide +kernel)
theorem mass43_6 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36368 23 :=
  (MassTree.append (MassTree.append (MassTree.append mass43_6_342 mass43_6_345) (MassTree.append mass43_6_348 mass43_6_351)) (MassTree.append (MassTree.append mass43_6_354 mass43_6_357) (MassTree.append mass43_6_360 mass43_6_363)))
end Inaba13.Fast
