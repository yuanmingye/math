import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R888
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass13_4_420 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3946 7 := .batch 3946 7 (by decide +kernel)
theorem mass13_4_427 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3953 7 := .batch 3953 7 (by decide +kernel)
theorem mass13_4_434 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3960 7 := .batch 3960 7 (by decide +kernel)
theorem mass13_4_441 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3967 7 := .batch 3967 7 (by decide +kernel)
theorem mass13_4_448 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3974 7 := .batch 3974 7 (by decide +kernel)
theorem mass13_4_455 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3981 7 := .batch 3981 7 (by decide +kernel)
theorem mass13_4_462 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3988 7 := .batch 3988 7 (by decide +kernel)
theorem mass13_4_469 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3995 7 := .batch 3995 7 (by decide +kernel)
theorem mass13_4_476 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 4002 7 := .batch 4002 7 (by decide +kernel)
theorem mass13_4_483 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 4009 4 := .batch 4009 4 (by decide +kernel)
theorem mass13_4 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3946 67 :=
  (MassTree.append (MassTree.append (MassTree.append mass13_4_420 mass13_4_427) (MassTree.append mass13_4_434 (MassTree.append mass13_4_441 mass13_4_448))) (MassTree.append (MassTree.append mass13_4_455 mass13_4_462) (MassTree.append mass13_4_469 (MassTree.append mass13_4_476 mass13_4_483))))
end Inaba13.Fast
