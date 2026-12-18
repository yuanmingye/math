import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1463
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass41_1_64 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31330 4 := .batch 31330 4 (by decide +kernel)
theorem mass41_1_68 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31350 4 := .batch 31350 4 (by decide +kernel)
theorem mass41_1_72 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31370 4 := .batch 31370 4 (by decide +kernel)
theorem mass41_1_76 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31390 4 := .batch 31390 4 (by decide +kernel)
theorem mass41_1_80 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31410 4 := .batch 31410 4 (by decide +kernel)
theorem mass41_1_84 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31430 4 := .batch 31430 4 (by decide +kernel)
theorem mass41_1_88 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31450 4 := .batch 31450 4 (by decide +kernel)
theorem mass41_1_92 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31470 4 := .batch 31470 4 (by decide +kernel)
theorem mass41_1_96 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31490 4 := .batch 31490 4 (by decide +kernel)
theorem mass41_1_100 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31510 4 := .batch 31510 4 (by decide +kernel)
theorem mass41_1_104 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31530 4 := .batch 31530 4 (by decide +kernel)
theorem mass41_1_108 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31550 4 := .batch 31550 4 (by decide +kernel)
theorem mass41_1_112 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31570 4 := .batch 31570 4 (by decide +kernel)
theorem mass41_1_116 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31590 4 := .batch 31590 4 (by decide +kernel)
theorem mass41_1_120 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31610 4 := .batch 31610 4 (by decide +kernel)
theorem mass41_1_124 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31630 4 := .batch 31630 4 (by decide +kernel)
theorem mass41_1 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31330 64 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass41_1_64 mass41_1_68) (MassTree.append mass41_1_72 mass41_1_76)) (MassTree.append (MassTree.append mass41_1_80 mass41_1_84) (MassTree.append mass41_1_88 mass41_1_92))) (MassTree.append (MassTree.append (MassTree.append mass41_1_96 mass41_1_100) (MassTree.append mass41_1_104 mass41_1_108)) (MassTree.append (MassTree.append mass41_1_112 mass41_1_116) (MassTree.append mass41_1_120 mass41_1_124))))
end Inaba13.Fast
