import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1463
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass41_4_256 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32290 4 := .batch 32290 4 (by decide +kernel)
theorem mass41_4_260 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32310 4 := .batch 32310 4 (by decide +kernel)
theorem mass41_4_264 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32330 4 := .batch 32330 4 (by decide +kernel)
theorem mass41_4_268 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32350 4 := .batch 32350 4 (by decide +kernel)
theorem mass41_4_272 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32370 4 := .batch 32370 4 (by decide +kernel)
theorem mass41_4_276 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32390 4 := .batch 32390 4 (by decide +kernel)
theorem mass41_4_280 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32410 4 := .batch 32410 4 (by decide +kernel)
theorem mass41_4_284 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32430 4 := .batch 32430 4 (by decide +kernel)
theorem mass41_4_288 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32450 4 := .batch 32450 4 (by decide +kernel)
theorem mass41_4_292 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32470 4 := .batch 32470 4 (by decide +kernel)
theorem mass41_4_296 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32490 4 := .batch 32490 4 (by decide +kernel)
theorem mass41_4_300 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32510 4 := .batch 32510 4 (by decide +kernel)
theorem mass41_4_304 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32530 4 := .batch 32530 4 (by decide +kernel)
theorem mass41_4_308 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32550 4 := .batch 32550 4 (by decide +kernel)
theorem mass41_4_312 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32570 4 := .batch 32570 4 (by decide +kernel)
theorem mass41_4_316 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32590 4 := .batch 32590 4 (by decide +kernel)
theorem mass41_4 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32290 64 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass41_4_256 mass41_4_260) (MassTree.append mass41_4_264 mass41_4_268)) (MassTree.append (MassTree.append mass41_4_272 mass41_4_276) (MassTree.append mass41_4_280 mass41_4_284))) (MassTree.append (MassTree.append (MassTree.append mass41_4_288 mass41_4_292) (MassTree.append mass41_4_296 mass41_4_300)) (MassTree.append (MassTree.append mass41_4_304 mass41_4_308) (MassTree.append mass41_4_312 mass41_4_316))))
end Inaba13.Fast
