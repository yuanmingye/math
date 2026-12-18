import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R485
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass8_1_192 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2064 12 := .batch 2064 12 (by decide +kernel)
theorem mass8_1_204 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2076 12 := .batch 2076 12 (by decide +kernel)
theorem mass8_1_216 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2088 12 := .batch 2088 12 (by decide +kernel)
theorem mass8_1_228 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2100 12 := .batch 2100 12 (by decide +kernel)
theorem mass8_1_240 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2112 12 := .batch 2112 12 (by decide +kernel)
theorem mass8_1_252 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2124 12 := .batch 2124 12 (by decide +kernel)
theorem mass8_1_264 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2136 12 := .batch 2136 12 (by decide +kernel)
theorem mass8_1_276 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2148 12 := .batch 2148 12 (by decide +kernel)
theorem mass8_1_288 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2160 12 := .batch 2160 12 (by decide +kernel)
theorem mass8_1_300 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2172 12 := .batch 2172 12 (by decide +kernel)
theorem mass8_1_312 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2184 5 := .batch 2184 5 (by decide +kernel)
theorem mass8_1 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2064 125 :=
  (MassTree.append (MassTree.append (MassTree.append mass8_1_192 mass8_1_204) (MassTree.append mass8_1_216 (MassTree.append mass8_1_228 mass8_1_240))) (MassTree.append (MassTree.append mass8_1_252 (MassTree.append mass8_1_264 mass8_1_276)) (MassTree.append mass8_1_288 (MassTree.append mass8_1_300 mass8_1_312))))
end Inaba13.Fast
