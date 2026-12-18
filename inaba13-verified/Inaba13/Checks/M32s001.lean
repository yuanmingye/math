import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R732
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass32_1_128 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15234 8 := .batch 15234 8 (by decide +kernel)
theorem mass32_1_136 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15274 8 := .batch 15274 8 (by decide +kernel)
theorem mass32_1_144 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15314 8 := .batch 15314 8 (by decide +kernel)
theorem mass32_1_152 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15354 8 := .batch 15354 8 (by decide +kernel)
theorem mass32_1_160 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15394 8 := .batch 15394 8 (by decide +kernel)
theorem mass32_1_168 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15434 8 := .batch 15434 8 (by decide +kernel)
theorem mass32_1_176 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15474 8 := .batch 15474 8 (by decide +kernel)
theorem mass32_1_184 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15514 8 := .batch 15514 8 (by decide +kernel)
theorem mass32_1_192 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15554 8 := .batch 15554 8 (by decide +kernel)
theorem mass32_1_200 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15594 8 := .batch 15594 8 (by decide +kernel)
theorem mass32_1_208 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15634 8 := .batch 15634 8 (by decide +kernel)
theorem mass32_1_216 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15674 8 := .batch 15674 8 (by decide +kernel)
theorem mass32_1_224 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15714 8 := .batch 15714 8 (by decide +kernel)
theorem mass32_1_232 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15754 8 := .batch 15754 8 (by decide +kernel)
theorem mass32_1_240 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15794 8 := .batch 15794 8 (by decide +kernel)
theorem mass32_1_248 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15834 8 := .batch 15834 8 (by decide +kernel)
theorem mass32_1 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15234 128 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass32_1_128 mass32_1_136) (MassTree.append mass32_1_144 mass32_1_152)) (MassTree.append (MassTree.append mass32_1_160 mass32_1_168) (MassTree.append mass32_1_176 mass32_1_184))) (MassTree.append (MassTree.append (MassTree.append mass32_1_192 mass32_1_200) (MassTree.append mass32_1_208 mass32_1_216)) (MassTree.append (MassTree.append mass32_1_224 mass32_1_232) (MassTree.append mass32_1_240 mass32_1_248))))
end Inaba13.Fast
