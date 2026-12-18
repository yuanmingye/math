import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R888
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass13_1_105 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3631 7 := .batch 3631 7 (by decide +kernel)
theorem mass13_1_112 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3638 7 := .batch 3638 7 (by decide +kernel)
theorem mass13_1_119 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3645 7 := .batch 3645 7 (by decide +kernel)
theorem mass13_1_126 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3652 7 := .batch 3652 7 (by decide +kernel)
theorem mass13_1_133 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3659 7 := .batch 3659 7 (by decide +kernel)
theorem mass13_1_140 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3666 7 := .batch 3666 7 (by decide +kernel)
theorem mass13_1_147 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3673 7 := .batch 3673 7 (by decide +kernel)
theorem mass13_1_154 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3680 7 := .batch 3680 7 (by decide +kernel)
theorem mass13_1_161 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3687 7 := .batch 3687 7 (by decide +kernel)
theorem mass13_1_168 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3694 7 := .batch 3694 7 (by decide +kernel)
theorem mass13_1_175 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3701 7 := .batch 3701 7 (by decide +kernel)
theorem mass13_1_182 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3708 7 := .batch 3708 7 (by decide +kernel)
theorem mass13_1_189 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3715 7 := .batch 3715 7 (by decide +kernel)
theorem mass13_1_196 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3722 7 := .batch 3722 7 (by decide +kernel)
theorem mass13_1_203 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3729 7 := .batch 3729 7 (by decide +kernel)
theorem mass13_1 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3631 105 :=
  (MassTree.append (MassTree.append (MassTree.append mass13_1_105 (MassTree.append mass13_1_112 mass13_1_119)) (MassTree.append (MassTree.append mass13_1_126 mass13_1_133) (MassTree.append mass13_1_140 mass13_1_147))) (MassTree.append (MassTree.append (MassTree.append mass13_1_154 mass13_1_161) (MassTree.append mass13_1_168 mass13_1_175)) (MassTree.append (MassTree.append mass13_1_182 mass13_1_189) (MassTree.append mass13_1_196 mass13_1_203))))
end Inaba13.Fast
