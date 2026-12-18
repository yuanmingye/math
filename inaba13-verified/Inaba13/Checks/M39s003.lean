import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1301
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass39_3_216 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28442 4 := .batch 28442 4 (by decide +kernel)
theorem mass39_3_220 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28462 4 := .batch 28462 4 (by decide +kernel)
theorem mass39_3_224 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28482 4 := .batch 28482 4 (by decide +kernel)
theorem mass39_3_228 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28502 4 := .batch 28502 4 (by decide +kernel)
theorem mass39_3_232 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28522 4 := .batch 28522 4 (by decide +kernel)
theorem mass39_3_236 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28542 4 := .batch 28542 4 (by decide +kernel)
theorem mass39_3_240 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28562 4 := .batch 28562 4 (by decide +kernel)
theorem mass39_3_244 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28582 4 := .batch 28582 4 (by decide +kernel)
theorem mass39_3_248 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28602 4 := .batch 28602 4 (by decide +kernel)
theorem mass39_3_252 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28622 4 := .batch 28622 4 (by decide +kernel)
theorem mass39_3_256 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28642 4 := .batch 28642 4 (by decide +kernel)
theorem mass39_3_260 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28662 4 := .batch 28662 4 (by decide +kernel)
theorem mass39_3_264 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28682 4 := .batch 28682 4 (by decide +kernel)
theorem mass39_3_268 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28702 4 := .batch 28702 4 (by decide +kernel)
theorem mass39_3_272 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28722 4 := .batch 28722 4 (by decide +kernel)
theorem mass39_3_276 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28742 4 := .batch 28742 4 (by decide +kernel)
theorem mass39_3_280 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28762 4 := .batch 28762 4 (by decide +kernel)
theorem mass39_3_284 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28782 4 := .batch 28782 4 (by decide +kernel)
theorem mass39_3 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28442 72 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass39_3_216 mass39_3_220) (MassTree.append mass39_3_224 mass39_3_228)) (MassTree.append (MassTree.append mass39_3_232 mass39_3_236) (MassTree.append mass39_3_240 (MassTree.append mass39_3_244 mass39_3_248)))) (MassTree.append (MassTree.append (MassTree.append mass39_3_252 mass39_3_256) (MassTree.append mass39_3_260 mass39_3_264)) (MassTree.append (MassTree.append mass39_3_268 mass39_3_272) (MassTree.append mass39_3_276 (MassTree.append mass39_3_280 mass39_3_284)))))
end Inaba13.Fast
