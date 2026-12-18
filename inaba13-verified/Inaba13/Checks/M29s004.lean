import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1150
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass29_4_320 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10113 5 := .batch 10113 5 (by decide +kernel)
theorem mass29_4_325 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10128 5 := .batch 10128 5 (by decide +kernel)
theorem mass29_4_330 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10143 5 := .batch 10143 5 (by decide +kernel)
theorem mass29_4_335 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10158 5 := .batch 10158 5 (by decide +kernel)
theorem mass29_4_340 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10173 5 := .batch 10173 5 (by decide +kernel)
theorem mass29_4_345 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10188 5 := .batch 10188 5 (by decide +kernel)
theorem mass29_4_350 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10203 5 := .batch 10203 5 (by decide +kernel)
theorem mass29_4_355 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10218 5 := .batch 10218 5 (by decide +kernel)
theorem mass29_4_360 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10233 5 := .batch 10233 5 (by decide +kernel)
theorem mass29_4_365 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10248 5 := .batch 10248 5 (by decide +kernel)
theorem mass29_4_370 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10263 5 := .batch 10263 5 (by decide +kernel)
theorem mass29_4_375 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10278 5 := .batch 10278 5 (by decide +kernel)
theorem mass29_4_380 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10293 5 := .batch 10293 5 (by decide +kernel)
theorem mass29_4_385 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10308 5 := .batch 10308 5 (by decide +kernel)
theorem mass29_4_390 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10323 5 := .batch 10323 5 (by decide +kernel)
theorem mass29_4_395 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10338 5 := .batch 10338 5 (by decide +kernel)
theorem mass29_4 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10113 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass29_4_320 mass29_4_325) (MassTree.append mass29_4_330 mass29_4_335)) (MassTree.append (MassTree.append mass29_4_340 mass29_4_345) (MassTree.append mass29_4_350 mass29_4_355))) (MassTree.append (MassTree.append (MassTree.append mass29_4_360 mass29_4_365) (MassTree.append mass29_4_370 mass29_4_375)) (MassTree.append (MassTree.append mass29_4_380 mass29_4_385) (MassTree.append mass29_4_390 mass29_4_395))))
end Inaba13.Fast
