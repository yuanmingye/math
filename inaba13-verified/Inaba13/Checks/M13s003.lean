import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R888
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass13_3_315 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3841 7 := .batch 3841 7 (by decide +kernel)
theorem mass13_3_322 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3848 7 := .batch 3848 7 (by decide +kernel)
theorem mass13_3_329 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3855 7 := .batch 3855 7 (by decide +kernel)
theorem mass13_3_336 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3862 7 := .batch 3862 7 (by decide +kernel)
theorem mass13_3_343 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3869 7 := .batch 3869 7 (by decide +kernel)
theorem mass13_3_350 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3876 7 := .batch 3876 7 (by decide +kernel)
theorem mass13_3_357 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3883 7 := .batch 3883 7 (by decide +kernel)
theorem mass13_3_364 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3890 7 := .batch 3890 7 (by decide +kernel)
theorem mass13_3_371 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3897 7 := .batch 3897 7 (by decide +kernel)
theorem mass13_3_378 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3904 7 := .batch 3904 7 (by decide +kernel)
theorem mass13_3_385 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3911 7 := .batch 3911 7 (by decide +kernel)
theorem mass13_3_392 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3918 7 := .batch 3918 7 (by decide +kernel)
theorem mass13_3_399 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3925 7 := .batch 3925 7 (by decide +kernel)
theorem mass13_3_406 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3932 7 := .batch 3932 7 (by decide +kernel)
theorem mass13_3_413 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3939 7 := .batch 3939 7 (by decide +kernel)
theorem mass13_3 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3841 105 :=
  (MassTree.append (MassTree.append (MassTree.append mass13_3_315 (MassTree.append mass13_3_322 mass13_3_329)) (MassTree.append (MassTree.append mass13_3_336 mass13_3_343) (MassTree.append mass13_3_350 mass13_3_357))) (MassTree.append (MassTree.append (MassTree.append mass13_3_364 mass13_3_371) (MassTree.append mass13_3_378 mass13_3_385)) (MassTree.append (MassTree.append mass13_3_392 mass13_3_399) (MassTree.append mass13_3_406 mass13_3_413))))
end Inaba13.Fast
