import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1707
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass44_4_216 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37562 3 := .batch 37562 3 (by decide +kernel)
theorem mass44_4_219 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37577 3 := .batch 37577 3 (by decide +kernel)
theorem mass44_4_222 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37592 3 := .batch 37592 3 (by decide +kernel)
theorem mass44_4_225 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37607 3 := .batch 37607 3 (by decide +kernel)
theorem mass44_4_228 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37622 3 := .batch 37622 3 (by decide +kernel)
theorem mass44_4_231 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37637 3 := .batch 37637 3 (by decide +kernel)
theorem mass44_4_234 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37652 3 := .batch 37652 3 (by decide +kernel)
theorem mass44_4_237 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37667 3 := .batch 37667 3 (by decide +kernel)
theorem mass44_4_240 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37682 3 := .batch 37682 3 (by decide +kernel)
theorem mass44_4_243 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37697 3 := .batch 37697 3 (by decide +kernel)
theorem mass44_4_246 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37712 3 := .batch 37712 3 (by decide +kernel)
theorem mass44_4_249 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37727 3 := .batch 37727 3 (by decide +kernel)
theorem mass44_4_252 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37742 3 := .batch 37742 3 (by decide +kernel)
theorem mass44_4_255 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37757 3 := .batch 37757 3 (by decide +kernel)
theorem mass44_4_258 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37772 3 := .batch 37772 3 (by decide +kernel)
theorem mass44_4_261 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37787 3 := .batch 37787 3 (by decide +kernel)
theorem mass44_4_264 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37802 3 := .batch 37802 3 (by decide +kernel)
theorem mass44_4_267 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37817 3 := .batch 37817 3 (by decide +kernel)
theorem mass44_4 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37562 54 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass44_4_216 mass44_4_219) (MassTree.append mass44_4_222 mass44_4_225)) (MassTree.append (MassTree.append mass44_4_228 mass44_4_231) (MassTree.append mass44_4_234 (MassTree.append mass44_4_237 mass44_4_240)))) (MassTree.append (MassTree.append (MassTree.append mass44_4_243 mass44_4_246) (MassTree.append mass44_4_249 mass44_4_252)) (MassTree.append (MassTree.append mass44_4_255 mass44_4_258) (MassTree.append mass44_4_261 (MassTree.append mass44_4_264 mass44_4_267)))))
end Inaba13.Fast
