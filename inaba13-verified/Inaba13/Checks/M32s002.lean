import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R732
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass32_2_256 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15874 8 := .batch 15874 8 (by decide +kernel)
theorem mass32_2_264 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15914 8 := .batch 15914 8 (by decide +kernel)
theorem mass32_2_272 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15954 8 := .batch 15954 8 (by decide +kernel)
theorem mass32_2_280 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15994 8 := .batch 15994 8 (by decide +kernel)
theorem mass32_2_288 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16034 8 := .batch 16034 8 (by decide +kernel)
theorem mass32_2_296 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16074 8 := .batch 16074 8 (by decide +kernel)
theorem mass32_2_304 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16114 8 := .batch 16114 8 (by decide +kernel)
theorem mass32_2_312 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16154 8 := .batch 16154 8 (by decide +kernel)
theorem mass32_2_320 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16194 8 := .batch 16194 8 (by decide +kernel)
theorem mass32_2_328 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16234 8 := .batch 16234 8 (by decide +kernel)
theorem mass32_2_336 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16274 8 := .batch 16274 8 (by decide +kernel)
theorem mass32_2_344 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16314 8 := .batch 16314 8 (by decide +kernel)
theorem mass32_2_352 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16354 8 := .batch 16354 8 (by decide +kernel)
theorem mass32_2_360 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 16394 5 := .batch 16394 5 (by decide +kernel)
theorem mass32_2 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15874 109 :=
  (MassTree.append (MassTree.append (MassTree.append mass32_2_256 (MassTree.append mass32_2_264 mass32_2_272)) (MassTree.append (MassTree.append mass32_2_280 mass32_2_288) (MassTree.append mass32_2_296 mass32_2_304))) (MassTree.append (MassTree.append mass32_2_312 (MassTree.append mass32_2_320 mass32_2_328)) (MassTree.append (MassTree.append mass32_2_336 mass32_2_344) (MassTree.append mass32_2_352 mass32_2_360))))
end Inaba13.Fast
