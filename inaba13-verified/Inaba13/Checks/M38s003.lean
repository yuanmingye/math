import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1219
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass38_3_225 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26663 5 := .batch 26663 5 (by decide +kernel)
theorem mass38_3_230 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26688 5 := .batch 26688 5 (by decide +kernel)
theorem mass38_3_235 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26713 5 := .batch 26713 5 (by decide +kernel)
theorem mass38_3_240 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26738 5 := .batch 26738 5 (by decide +kernel)
theorem mass38_3_245 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26763 5 := .batch 26763 5 (by decide +kernel)
theorem mass38_3_250 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26788 5 := .batch 26788 5 (by decide +kernel)
theorem mass38_3_255 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26813 5 := .batch 26813 5 (by decide +kernel)
theorem mass38_3_260 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26838 5 := .batch 26838 5 (by decide +kernel)
theorem mass38_3_265 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26863 5 := .batch 26863 5 (by decide +kernel)
theorem mass38_3_270 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26888 5 := .batch 26888 5 (by decide +kernel)
theorem mass38_3_275 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26913 5 := .batch 26913 5 (by decide +kernel)
theorem mass38_3_280 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26938 5 := .batch 26938 5 (by decide +kernel)
theorem mass38_3_285 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26963 5 := .batch 26963 5 (by decide +kernel)
theorem mass38_3_290 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26988 5 := .batch 26988 5 (by decide +kernel)
theorem mass38_3_295 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27013 5 := .batch 27013 5 (by decide +kernel)
theorem mass38_3 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26663 75 :=
  (MassTree.append (MassTree.append (MassTree.append mass38_3_225 (MassTree.append mass38_3_230 mass38_3_235)) (MassTree.append (MassTree.append mass38_3_240 mass38_3_245) (MassTree.append mass38_3_250 mass38_3_255))) (MassTree.append (MassTree.append (MassTree.append mass38_3_260 mass38_3_265) (MassTree.append mass38_3_270 mass38_3_275)) (MassTree.append (MassTree.append mass38_3_280 mass38_3_285) (MassTree.append mass38_3_290 mass38_3_295))))
end Inaba13.Fast
