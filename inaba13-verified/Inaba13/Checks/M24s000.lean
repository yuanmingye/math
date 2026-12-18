import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R644
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass24_0_0 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 4993 9 := .batch 4993 9 (by decide +kernel)
theorem mass24_0_9 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5020 9 := .batch 5020 9 (by decide +kernel)
theorem mass24_0_18 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5047 9 := .batch 5047 9 (by decide +kernel)
theorem mass24_0_27 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5074 9 := .batch 5074 9 (by decide +kernel)
theorem mass24_0_36 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5101 9 := .batch 5101 9 (by decide +kernel)
theorem mass24_0_45 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5128 9 := .batch 5128 9 (by decide +kernel)
theorem mass24_0_54 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5155 9 := .batch 5155 9 (by decide +kernel)
theorem mass24_0_63 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5182 9 := .batch 5182 9 (by decide +kernel)
theorem mass24_0_72 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5209 9 := .batch 5209 9 (by decide +kernel)
theorem mass24_0_81 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5236 9 := .batch 5236 9 (by decide +kernel)
theorem mass24_0_90 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5263 9 := .batch 5263 9 (by decide +kernel)
theorem mass24_0_99 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5290 9 := .batch 5290 9 (by decide +kernel)
theorem mass24_0_108 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5317 9 := .batch 5317 9 (by decide +kernel)
theorem mass24_0_117 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5344 9 := .batch 5344 9 (by decide +kernel)
theorem mass24_0_126 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5371 9 := .batch 5371 9 (by decide +kernel)
theorem mass24_0_135 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 5398 9 := .batch 5398 9 (by decide +kernel)
theorem mass24_0 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 4993 144 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass24_0_0 mass24_0_9) (MassTree.append mass24_0_18 mass24_0_27)) (MassTree.append (MassTree.append mass24_0_36 mass24_0_45) (MassTree.append mass24_0_54 mass24_0_63))) (MassTree.append (MassTree.append (MassTree.append mass24_0_72 mass24_0_81) (MassTree.append mass24_0_90 mass24_0_99)) (MassTree.append (MassTree.append mass24_0_108 mass24_0_117) (MassTree.append mass24_0_126 mass24_0_135))))
end Inaba13.Fast
