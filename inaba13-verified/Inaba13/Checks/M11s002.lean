import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R700
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass11_2_256 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3052 8 := .batch 3052 8 (by decide +kernel)
theorem mass11_2_264 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3060 8 := .batch 3060 8 (by decide +kernel)
theorem mass11_2_272 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3068 8 := .batch 3068 8 (by decide +kernel)
theorem mass11_2_280 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3076 8 := .batch 3076 8 (by decide +kernel)
theorem mass11_2_288 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3084 8 := .batch 3084 8 (by decide +kernel)
theorem mass11_2_296 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3092 8 := .batch 3092 8 (by decide +kernel)
theorem mass11_2_304 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3100 8 := .batch 3100 8 (by decide +kernel)
theorem mass11_2_312 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3108 8 := .batch 3108 8 (by decide +kernel)
theorem mass11_2_320 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3116 8 := .batch 3116 8 (by decide +kernel)
theorem mass11_2_328 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3124 8 := .batch 3124 8 (by decide +kernel)
theorem mass11_2_336 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3132 8 := .batch 3132 8 (by decide +kernel)
theorem mass11_2_344 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3140 8 := .batch 3140 8 (by decide +kernel)
theorem mass11_2_352 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3148 8 := .batch 3148 8 (by decide +kernel)
theorem mass11_2_360 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3156 6 := .batch 3156 6 (by decide +kernel)
theorem mass11_2 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3052 110 :=
  (MassTree.append (MassTree.append (MassTree.append mass11_2_256 (MassTree.append mass11_2_264 mass11_2_272)) (MassTree.append (MassTree.append mass11_2_280 mass11_2_288) (MassTree.append mass11_2_296 mass11_2_304))) (MassTree.append (MassTree.append mass11_2_312 (MassTree.append mass11_2_320 mass11_2_328)) (MassTree.append (MassTree.append mass11_2_336 mass11_2_344) (MassTree.append mass11_2_352 mass11_2_360))))
end Inaba13.Fast
