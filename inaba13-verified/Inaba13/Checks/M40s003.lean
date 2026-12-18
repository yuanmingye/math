import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1382
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass40_3_204 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30206 4 := .batch 30206 4 (by decide +kernel)
theorem mass40_3_208 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30226 4 := .batch 30226 4 (by decide +kernel)
theorem mass40_3_212 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30246 4 := .batch 30246 4 (by decide +kernel)
theorem mass40_3_216 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30266 4 := .batch 30266 4 (by decide +kernel)
theorem mass40_3_220 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30286 4 := .batch 30286 4 (by decide +kernel)
theorem mass40_3_224 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30306 4 := .batch 30306 4 (by decide +kernel)
theorem mass40_3_228 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30326 4 := .batch 30326 4 (by decide +kernel)
theorem mass40_3_232 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30346 4 := .batch 30346 4 (by decide +kernel)
theorem mass40_3_236 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30366 4 := .batch 30366 4 (by decide +kernel)
theorem mass40_3_240 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30386 4 := .batch 30386 4 (by decide +kernel)
theorem mass40_3_244 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30406 4 := .batch 30406 4 (by decide +kernel)
theorem mass40_3_248 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30426 4 := .batch 30426 4 (by decide +kernel)
theorem mass40_3_252 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30446 4 := .batch 30446 4 (by decide +kernel)
theorem mass40_3_256 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30466 4 := .batch 30466 4 (by decide +kernel)
theorem mass40_3_260 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30486 4 := .batch 30486 4 (by decide +kernel)
theorem mass40_3_264 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30506 4 := .batch 30506 4 (by decide +kernel)
theorem mass40_3_268 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30526 4 := .batch 30526 4 (by decide +kernel)
theorem mass40_3 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30206 68 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass40_3_204 mass40_3_208) (MassTree.append mass40_3_212 mass40_3_216)) (MassTree.append (MassTree.append mass40_3_220 mass40_3_224) (MassTree.append mass40_3_228 mass40_3_232))) (MassTree.append (MassTree.append (MassTree.append mass40_3_236 mass40_3_240) (MassTree.append mass40_3_244 mass40_3_248)) (MassTree.append (MassTree.append mass40_3_252 mass40_3_256) (MassTree.append mass40_3_260 (MassTree.append mass40_3_264 mass40_3_268)))))
end Inaba13.Fast
