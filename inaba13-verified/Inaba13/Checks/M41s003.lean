import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1463
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass41_3_192 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31970 4 := .batch 31970 4 (by decide +kernel)
theorem mass41_3_196 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31990 4 := .batch 31990 4 (by decide +kernel)
theorem mass41_3_200 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32010 4 := .batch 32010 4 (by decide +kernel)
theorem mass41_3_204 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32030 4 := .batch 32030 4 (by decide +kernel)
theorem mass41_3_208 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32050 4 := .batch 32050 4 (by decide +kernel)
theorem mass41_3_212 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32070 4 := .batch 32070 4 (by decide +kernel)
theorem mass41_3_216 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32090 4 := .batch 32090 4 (by decide +kernel)
theorem mass41_3_220 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32110 4 := .batch 32110 4 (by decide +kernel)
theorem mass41_3_224 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32130 4 := .batch 32130 4 (by decide +kernel)
theorem mass41_3_228 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32150 4 := .batch 32150 4 (by decide +kernel)
theorem mass41_3_232 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32170 4 := .batch 32170 4 (by decide +kernel)
theorem mass41_3_236 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32190 4 := .batch 32190 4 (by decide +kernel)
theorem mass41_3_240 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32210 4 := .batch 32210 4 (by decide +kernel)
theorem mass41_3_244 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32230 4 := .batch 32230 4 (by decide +kernel)
theorem mass41_3_248 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32250 4 := .batch 32250 4 (by decide +kernel)
theorem mass41_3_252 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32270 4 := .batch 32270 4 (by decide +kernel)
theorem mass41_3 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31970 64 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass41_3_192 mass41_3_196) (MassTree.append mass41_3_200 mass41_3_204)) (MassTree.append (MassTree.append mass41_3_208 mass41_3_212) (MassTree.append mass41_3_216 mass41_3_220))) (MassTree.append (MassTree.append (MassTree.append mass41_3_224 mass41_3_228) (MassTree.append mass41_3_232 mass41_3_236)) (MassTree.append (MassTree.append mass41_3_240 mass41_3_244) (MassTree.append mass41_3_248 mass41_3_252))))
end Inaba13.Fast
