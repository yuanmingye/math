import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R310
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass5_0_0 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1216 20 := .batch 1216 20 (by decide +kernel)
theorem mass5_0_20 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1236 20 := .batch 1236 20 (by decide +kernel)
theorem mass5_0_40 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1256 20 := .batch 1256 20 (by decide +kernel)
theorem mass5_0_60 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1276 20 := .batch 1276 20 (by decide +kernel)
theorem mass5_0_80 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1296 20 := .batch 1296 20 (by decide +kernel)
theorem mass5_0_100 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1316 20 := .batch 1316 20 (by decide +kernel)
theorem mass5_0_120 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1336 20 := .batch 1336 20 (by decide +kernel)
theorem mass5_0_140 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1356 20 := .batch 1356 20 (by decide +kernel)
theorem mass5_0_160 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1376 20 := .batch 1376 20 (by decide +kernel)
theorem mass5_0_180 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1396 3 := .batch 1396 3 (by decide +kernel)
theorem mass5_0 : MassTree weights0 1216 1 rx310 ry310 620 6283390000 1216 183 :=
  (MassTree.append (MassTree.append (MassTree.append mass5_0_0 mass5_0_20) (MassTree.append mass5_0_40 (MassTree.append mass5_0_60 mass5_0_80))) (MassTree.append (MassTree.append mass5_0_100 mass5_0_120) (MassTree.append mass5_0_140 (MassTree.append mass5_0_160 mass5_0_180))))
end Inaba13.Fast
