import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1951
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass47_5_240 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43154 3 := .batch 43154 3 (by decide +kernel)
theorem mass47_5_243 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43169 3 := .batch 43169 3 (by decide +kernel)
theorem mass47_5_246 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43184 3 := .batch 43184 3 (by decide +kernel)
theorem mass47_5_249 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43199 3 := .batch 43199 3 (by decide +kernel)
theorem mass47_5_252 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43214 3 := .batch 43214 3 (by decide +kernel)
theorem mass47_5_255 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43229 3 := .batch 43229 3 (by decide +kernel)
theorem mass47_5_258 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43244 3 := .batch 43244 3 (by decide +kernel)
theorem mass47_5_261 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43259 3 := .batch 43259 3 (by decide +kernel)
theorem mass47_5_264 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43274 3 := .batch 43274 3 (by decide +kernel)
theorem mass47_5_267 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43289 3 := .batch 43289 3 (by decide +kernel)
theorem mass47_5_270 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43304 3 := .batch 43304 3 (by decide +kernel)
theorem mass47_5_273 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43319 3 := .batch 43319 3 (by decide +kernel)
theorem mass47_5_276 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43334 3 := .batch 43334 3 (by decide +kernel)
theorem mass47_5_279 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43349 3 := .batch 43349 3 (by decide +kernel)
theorem mass47_5_282 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43364 3 := .batch 43364 3 (by decide +kernel)
theorem mass47_5_285 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43379 3 := .batch 43379 3 (by decide +kernel)
theorem mass47_5 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43154 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass47_5_240 mass47_5_243) (MassTree.append mass47_5_246 mass47_5_249)) (MassTree.append (MassTree.append mass47_5_252 mass47_5_255) (MassTree.append mass47_5_258 mass47_5_261))) (MassTree.append (MassTree.append (MassTree.append mass47_5_264 mass47_5_267) (MassTree.append mass47_5_270 mass47_5_273)) (MassTree.append (MassTree.append mass47_5_276 mass47_5_279) (MassTree.append mass47_5_282 mass47_5_285))))
end Inaba13.Fast
