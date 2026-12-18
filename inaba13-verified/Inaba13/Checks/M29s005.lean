import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1150
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass29_5_400 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10353 5 := .batch 10353 5 (by decide +kernel)
theorem mass29_5_405 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10368 5 := .batch 10368 5 (by decide +kernel)
theorem mass29_5_410 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10383 5 := .batch 10383 5 (by decide +kernel)
theorem mass29_5_415 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10398 1 := .batch 10398 1 (by decide +kernel)
theorem mass29_5 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10353 16 :=
  (MassTree.append (MassTree.append mass29_5_400 mass29_5_405) (MassTree.append mass29_5_410 mass29_5_415))
end Inaba13.Fast
