import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1707
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass44_3_162 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37292 3 := .batch 37292 3 (by decide +kernel)
theorem mass44_3_165 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37307 3 := .batch 37307 3 (by decide +kernel)
theorem mass44_3_168 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37322 3 := .batch 37322 3 (by decide +kernel)
theorem mass44_3_171 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37337 3 := .batch 37337 3 (by decide +kernel)
theorem mass44_3_174 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37352 3 := .batch 37352 3 (by decide +kernel)
theorem mass44_3_177 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37367 3 := .batch 37367 3 (by decide +kernel)
theorem mass44_3_180 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37382 3 := .batch 37382 3 (by decide +kernel)
theorem mass44_3_183 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37397 3 := .batch 37397 3 (by decide +kernel)
theorem mass44_3_186 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37412 3 := .batch 37412 3 (by decide +kernel)
theorem mass44_3_189 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37427 3 := .batch 37427 3 (by decide +kernel)
theorem mass44_3_192 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37442 3 := .batch 37442 3 (by decide +kernel)
theorem mass44_3_195 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37457 3 := .batch 37457 3 (by decide +kernel)
theorem mass44_3_198 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37472 3 := .batch 37472 3 (by decide +kernel)
theorem mass44_3_201 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37487 3 := .batch 37487 3 (by decide +kernel)
theorem mass44_3_204 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37502 3 := .batch 37502 3 (by decide +kernel)
theorem mass44_3_207 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37517 3 := .batch 37517 3 (by decide +kernel)
theorem mass44_3_210 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37532 3 := .batch 37532 3 (by decide +kernel)
theorem mass44_3_213 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37547 3 := .batch 37547 3 (by decide +kernel)
theorem mass44_3 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37292 54 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass44_3_162 mass44_3_165) (MassTree.append mass44_3_168 mass44_3_171)) (MassTree.append (MassTree.append mass44_3_174 mass44_3_177) (MassTree.append mass44_3_180 (MassTree.append mass44_3_183 mass44_3_186)))) (MassTree.append (MassTree.append (MassTree.append mass44_3_189 mass44_3_192) (MassTree.append mass44_3_195 mass44_3_198)) (MassTree.append (MassTree.append mass44_3_201 mass44_3_204) (MassTree.append mass44_3_207 (MassTree.append mass44_3_210 mass44_3_213)))))
end Inaba13.Fast
