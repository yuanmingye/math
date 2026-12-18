import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R888
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass13_2_210 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3736 7 := .batch 3736 7 (by decide +kernel)
theorem mass13_2_217 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3743 7 := .batch 3743 7 (by decide +kernel)
theorem mass13_2_224 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3750 7 := .batch 3750 7 (by decide +kernel)
theorem mass13_2_231 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3757 7 := .batch 3757 7 (by decide +kernel)
theorem mass13_2_238 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3764 7 := .batch 3764 7 (by decide +kernel)
theorem mass13_2_245 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3771 7 := .batch 3771 7 (by decide +kernel)
theorem mass13_2_252 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3778 7 := .batch 3778 7 (by decide +kernel)
theorem mass13_2_259 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3785 7 := .batch 3785 7 (by decide +kernel)
theorem mass13_2_266 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3792 7 := .batch 3792 7 (by decide +kernel)
theorem mass13_2_273 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3799 7 := .batch 3799 7 (by decide +kernel)
theorem mass13_2_280 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3806 7 := .batch 3806 7 (by decide +kernel)
theorem mass13_2_287 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3813 7 := .batch 3813 7 (by decide +kernel)
theorem mass13_2_294 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3820 7 := .batch 3820 7 (by decide +kernel)
theorem mass13_2_301 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3827 7 := .batch 3827 7 (by decide +kernel)
theorem mass13_2_308 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3834 7 := .batch 3834 7 (by decide +kernel)
theorem mass13_2 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3736 105 :=
  (MassTree.append (MassTree.append (MassTree.append mass13_2_210 (MassTree.append mass13_2_217 mass13_2_224)) (MassTree.append (MassTree.append mass13_2_231 mass13_2_238) (MassTree.append mass13_2_245 mass13_2_252))) (MassTree.append (MassTree.append (MassTree.append mass13_2_259 mass13_2_266) (MassTree.append mass13_2_273 mass13_2_280)) (MassTree.append (MassTree.append mass13_2_287 mass13_2_294) (MassTree.append mass13_2_301 mass13_2_308))))
end Inaba13.Fast
