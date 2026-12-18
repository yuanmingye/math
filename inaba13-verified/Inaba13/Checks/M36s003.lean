import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1057
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass36_3_255 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23165 5 := .batch 23165 5 (by decide +kernel)
theorem mass36_3_260 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23190 5 := .batch 23190 5 (by decide +kernel)
theorem mass36_3_265 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23215 5 := .batch 23215 5 (by decide +kernel)
theorem mass36_3_270 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23240 5 := .batch 23240 5 (by decide +kernel)
theorem mass36_3_275 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23265 5 := .batch 23265 5 (by decide +kernel)
theorem mass36_3_280 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23290 5 := .batch 23290 5 (by decide +kernel)
theorem mass36_3_285 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23315 5 := .batch 23315 5 (by decide +kernel)
theorem mass36_3_290 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23340 5 := .batch 23340 5 (by decide +kernel)
theorem mass36_3_295 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23365 5 := .batch 23365 5 (by decide +kernel)
theorem mass36_3_300 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23390 5 := .batch 23390 5 (by decide +kernel)
theorem mass36_3_305 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23415 5 := .batch 23415 5 (by decide +kernel)
theorem mass36_3_310 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23440 5 := .batch 23440 5 (by decide +kernel)
theorem mass36_3_315 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23465 5 := .batch 23465 5 (by decide +kernel)
theorem mass36_3_320 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23490 5 := .batch 23490 5 (by decide +kernel)
theorem mass36_3_325 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23515 5 := .batch 23515 5 (by decide +kernel)
theorem mass36_3_330 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23540 5 := .batch 23540 5 (by decide +kernel)
theorem mass36_3_335 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23565 5 := .batch 23565 5 (by decide +kernel)
theorem mass36_3 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23165 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass36_3_255 mass36_3_260) (MassTree.append mass36_3_265 mass36_3_270)) (MassTree.append (MassTree.append mass36_3_275 mass36_3_280) (MassTree.append mass36_3_285 mass36_3_290))) (MassTree.append (MassTree.append (MassTree.append mass36_3_295 mass36_3_300) (MassTree.append mass36_3_305 mass36_3_310)) (MassTree.append (MassTree.append mass36_3_315 mass36_3_320) (MassTree.append mass36_3_325 (MassTree.append mass36_3_330 mass36_3_335)))))
end Inaba13.Fast
