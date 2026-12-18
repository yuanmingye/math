import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R460
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass21_0_0 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3381 13 := .batch 3381 13 (by decide +kernel)
theorem mass21_0_13 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3420 13 := .batch 3420 13 (by decide +kernel)
theorem mass21_0_26 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3459 13 := .batch 3459 13 (by decide +kernel)
theorem mass21_0_39 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3498 13 := .batch 3498 13 (by decide +kernel)
theorem mass21_0_52 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3537 13 := .batch 3537 13 (by decide +kernel)
theorem mass21_0_65 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3576 13 := .batch 3576 13 (by decide +kernel)
theorem mass21_0_78 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3615 13 := .batch 3615 13 (by decide +kernel)
theorem mass21_0_91 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3654 13 := .batch 3654 13 (by decide +kernel)
theorem mass21_0_104 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3693 13 := .batch 3693 13 (by decide +kernel)
theorem mass21_0_117 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3732 13 := .batch 3732 13 (by decide +kernel)
theorem mass21_0_130 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3771 13 := .batch 3771 13 (by decide +kernel)
theorem mass21_0_143 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3810 13 := .batch 3810 13 (by decide +kernel)
theorem mass21_0_156 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3849 13 := .batch 3849 13 (by decide +kernel)
theorem mass21_0_169 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3888 13 := .batch 3888 13 (by decide +kernel)
theorem mass21_0_182 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3927 13 := .batch 3927 13 (by decide +kernel)
theorem mass21_0 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3381 195 :=
  (MassTree.append (MassTree.append (MassTree.append mass21_0_0 (MassTree.append mass21_0_13 mass21_0_26)) (MassTree.append (MassTree.append mass21_0_39 mass21_0_52) (MassTree.append mass21_0_65 mass21_0_78))) (MassTree.append (MassTree.append (MassTree.append mass21_0_91 mass21_0_104) (MassTree.append mass21_0_117 mass21_0_130)) (MassTree.append (MassTree.append mass21_0_143 mass21_0_156) (MassTree.append mass21_0_169 mass21_0_182))))
end Inaba13.Fast
