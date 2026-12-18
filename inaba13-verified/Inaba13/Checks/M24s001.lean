import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R644
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass24_1_144 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5425 9 := .batch 5425 9 (by decide +kernel)
theorem mass24_1_153 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5452 9 := .batch 5452 9 (by decide +kernel)
theorem mass24_1_162 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5479 9 := .batch 5479 9 (by decide +kernel)
theorem mass24_1_171 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5506 9 := .batch 5506 9 (by decide +kernel)
theorem mass24_1_180 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5533 9 := .batch 5533 9 (by decide +kernel)
theorem mass24_1_189 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5560 9 := .batch 5560 9 (by decide +kernel)
theorem mass24_1_198 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5587 9 := .batch 5587 9 (by decide +kernel)
theorem mass24_1_207 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5614 9 := .batch 5614 9 (by decide +kernel)
theorem mass24_1_216 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5641 9 := .batch 5641 9 (by decide +kernel)
theorem mass24_1_225 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5668 9 := .batch 5668 9 (by decide +kernel)
theorem mass24_1_234 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5695 9 := .batch 5695 9 (by decide +kernel)
theorem mass24_1_243 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5722 9 := .batch 5722 9 (by decide +kernel)
theorem mass24_1_252 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5749 9 := .batch 5749 9 (by decide +kernel)
theorem mass24_1_261 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5776 9 := .batch 5776 9 (by decide +kernel)
theorem mass24_1_270 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5803 8 := .batch 5803 8 (by decide +kernel)
theorem mass24_1 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5425 134 :=
  (MassTree.append (MassTree.append (MassTree.append mass24_1_144 (MassTree.append mass24_1_153 mass24_1_162)) (MassTree.append (MassTree.append mass24_1_171 mass24_1_180) (MassTree.append mass24_1_189 mass24_1_198))) (MassTree.append (MassTree.append (MassTree.append mass24_1_207 mass24_1_216) (MassTree.append mass24_1_225 mass24_1_234)) (MassTree.append (MassTree.append mass24_1_243 mass24_1_252) (MassTree.append mass24_1_261 mass24_1_270))))
end Inaba13.Fast
