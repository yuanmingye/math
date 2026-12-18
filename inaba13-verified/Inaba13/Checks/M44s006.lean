import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1707
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass44_6_324 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38102 3 := .batch 38102 3 (by decide +kernel)
theorem mass44_6_327 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38117 3 := .batch 38117 3 (by decide +kernel)
theorem mass44_6_330 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38132 3 := .batch 38132 3 (by decide +kernel)
theorem mass44_6_333 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38147 3 := .batch 38147 3 (by decide +kernel)
theorem mass44_6_336 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38162 3 := .batch 38162 3 (by decide +kernel)
theorem mass44_6_339 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38177 3 := .batch 38177 3 (by decide +kernel)
theorem mass44_6_342 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38192 3 := .batch 38192 3 (by decide +kernel)
theorem mass44_6_345 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38207 3 := .batch 38207 3 (by decide +kernel)
theorem mass44_6_348 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38222 3 := .batch 38222 3 (by decide +kernel)
theorem mass44_6_351 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38237 3 := .batch 38237 3 (by decide +kernel)
theorem mass44_6_354 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38252 3 := .batch 38252 3 (by decide +kernel)
theorem mass44_6_357 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38267 3 := .batch 38267 3 (by decide +kernel)
theorem mass44_6_360 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38282 3 := .batch 38282 3 (by decide +kernel)
theorem mass44_6_363 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38297 2 := .batch 38297 2 (by decide +kernel)
theorem mass44_6 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 38102 41 :=
  (MassTree.append (MassTree.append (MassTree.append mass44_6_324 (MassTree.append mass44_6_327 mass44_6_330)) (MassTree.append (MassTree.append mass44_6_333 mass44_6_336) (MassTree.append mass44_6_339 mass44_6_342))) (MassTree.append (MassTree.append mass44_6_345 (MassTree.append mass44_6_348 mass44_6_351)) (MassTree.append (MassTree.append mass44_6_354 mass44_6_357) (MassTree.append mass44_6_360 mass44_6_363))))
end Inaba13.Fast
