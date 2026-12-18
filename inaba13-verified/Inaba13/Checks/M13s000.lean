import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R888
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass13_0_0 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3526 7 := .batch 3526 7 (by decide +kernel)
theorem mass13_0_7 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3533 7 := .batch 3533 7 (by decide +kernel)
theorem mass13_0_14 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3540 7 := .batch 3540 7 (by decide +kernel)
theorem mass13_0_21 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3547 7 := .batch 3547 7 (by decide +kernel)
theorem mass13_0_28 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3554 7 := .batch 3554 7 (by decide +kernel)
theorem mass13_0_35 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3561 7 := .batch 3561 7 (by decide +kernel)
theorem mass13_0_42 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3568 7 := .batch 3568 7 (by decide +kernel)
theorem mass13_0_49 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3575 7 := .batch 3575 7 (by decide +kernel)
theorem mass13_0_56 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3582 7 := .batch 3582 7 (by decide +kernel)
theorem mass13_0_63 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3589 7 := .batch 3589 7 (by decide +kernel)
theorem mass13_0_70 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3596 7 := .batch 3596 7 (by decide +kernel)
theorem mass13_0_77 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3603 7 := .batch 3603 7 (by decide +kernel)
theorem mass13_0_84 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3610 7 := .batch 3610 7 (by decide +kernel)
theorem mass13_0_91 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3617 7 := .batch 3617 7 (by decide +kernel)
theorem mass13_0_98 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3624 7 := .batch 3624 7 (by decide +kernel)
theorem mass13_0 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3526 105 :=
  (MassTree.append (MassTree.append (MassTree.append mass13_0_0 (MassTree.append mass13_0_7 mass13_0_14)) (MassTree.append (MassTree.append mass13_0_21 mass13_0_28) (MassTree.append mass13_0_35 mass13_0_42))) (MassTree.append (MassTree.append (MassTree.append mass13_0_49 mass13_0_56) (MassTree.append mass13_0_63 mass13_0_70)) (MassTree.append (MassTree.append mass13_0_77 mass13_0_84) (MassTree.append mass13_0_91 mass13_0_98))))
end Inaba13.Fast
