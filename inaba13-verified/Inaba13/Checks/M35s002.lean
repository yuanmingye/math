import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R976
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass35_2_192 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21026 6 := .batch 21026 6 (by decide +kernel)
theorem mass35_2_198 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21056 6 := .batch 21056 6 (by decide +kernel)
theorem mass35_2_204 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21086 6 := .batch 21086 6 (by decide +kernel)
theorem mass35_2_210 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21116 6 := .batch 21116 6 (by decide +kernel)
theorem mass35_2_216 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21146 6 := .batch 21146 6 (by decide +kernel)
theorem mass35_2_222 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21176 6 := .batch 21176 6 (by decide +kernel)
theorem mass35_2_228 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21206 6 := .batch 21206 6 (by decide +kernel)
theorem mass35_2_234 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21236 6 := .batch 21236 6 (by decide +kernel)
theorem mass35_2_240 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21266 6 := .batch 21266 6 (by decide +kernel)
theorem mass35_2_246 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21296 6 := .batch 21296 6 (by decide +kernel)
theorem mass35_2_252 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21326 6 := .batch 21326 6 (by decide +kernel)
theorem mass35_2_258 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21356 6 := .batch 21356 6 (by decide +kernel)
theorem mass35_2_264 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21386 6 := .batch 21386 6 (by decide +kernel)
theorem mass35_2_270 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21416 6 := .batch 21416 6 (by decide +kernel)
theorem mass35_2_276 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21446 6 := .batch 21446 6 (by decide +kernel)
theorem mass35_2_282 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21476 6 := .batch 21476 6 (by decide +kernel)
theorem mass35_2 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21026 96 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass35_2_192 mass35_2_198) (MassTree.append mass35_2_204 mass35_2_210)) (MassTree.append (MassTree.append mass35_2_216 mass35_2_222) (MassTree.append mass35_2_228 mass35_2_234))) (MassTree.append (MassTree.append (MassTree.append mass35_2_240 mass35_2_246) (MassTree.append mass35_2_252 mass35_2_258)) (MassTree.append (MassTree.append mass35_2_264 mass35_2_270) (MassTree.append mass35_2_276 mass35_2_282))))
end Inaba13.Fast
