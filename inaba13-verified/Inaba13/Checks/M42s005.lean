import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1545
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass42_5_300 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34334 4 := .batch 34334 4 (by decide +kernel)
theorem mass42_5_304 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34354 4 := .batch 34354 4 (by decide +kernel)
theorem mass42_5_308 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34374 4 := .batch 34374 4 (by decide +kernel)
theorem mass42_5_312 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34394 4 := .batch 34394 4 (by decide +kernel)
theorem mass42_5_316 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34414 4 := .batch 34414 4 (by decide +kernel)
theorem mass42_5_320 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34434 4 := .batch 34434 4 (by decide +kernel)
theorem mass42_5_324 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34454 4 := .batch 34454 4 (by decide +kernel)
theorem mass42_5_328 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34474 4 := .batch 34474 4 (by decide +kernel)
theorem mass42_5_332 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34494 4 := .batch 34494 4 (by decide +kernel)
theorem mass42_5_336 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34514 4 := .batch 34514 4 (by decide +kernel)
theorem mass42_5_340 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34534 4 := .batch 34534 4 (by decide +kernel)
theorem mass42_5_344 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34554 4 := .batch 34554 4 (by decide +kernel)
theorem mass42_5_348 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34574 4 := .batch 34574 4 (by decide +kernel)
theorem mass42_5_352 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34594 4 := .batch 34594 4 (by decide +kernel)
theorem mass42_5_356 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34614 4 := .batch 34614 4 (by decide +kernel)
theorem mass42_5 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34334 60 :=
  (MassTree.append (MassTree.append (MassTree.append mass42_5_300 (MassTree.append mass42_5_304 mass42_5_308)) (MassTree.append (MassTree.append mass42_5_312 mass42_5_316) (MassTree.append mass42_5_320 mass42_5_324))) (MassTree.append (MassTree.append (MassTree.append mass42_5_328 mass42_5_332) (MassTree.append mass42_5_336 mass42_5_340)) (MassTree.append (MassTree.append mass42_5_344 mass42_5_348) (MassTree.append mass42_5_352 mass42_5_356))))
end Inaba13.Fast
