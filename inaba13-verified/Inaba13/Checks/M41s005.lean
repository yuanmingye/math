import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1463
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass41_5_320 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32610 4 := .batch 32610 4 (by decide +kernel)
theorem mass41_5_324 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32630 4 := .batch 32630 4 (by decide +kernel)
theorem mass41_5_328 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32650 4 := .batch 32650 4 (by decide +kernel)
theorem mass41_5_332 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32670 4 := .batch 32670 4 (by decide +kernel)
theorem mass41_5_336 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32690 4 := .batch 32690 4 (by decide +kernel)
theorem mass41_5_340 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32710 4 := .batch 32710 4 (by decide +kernel)
theorem mass41_5_344 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32730 4 := .batch 32730 4 (by decide +kernel)
theorem mass41_5_348 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32750 4 := .batch 32750 4 (by decide +kernel)
theorem mass41_5_352 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32770 4 := .batch 32770 4 (by decide +kernel)
theorem mass41_5_356 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32790 4 := .batch 32790 4 (by decide +kernel)
theorem mass41_5_360 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32810 4 := .batch 32810 4 (by decide +kernel)
theorem mass41_5_364 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32830 1 := .batch 32830 1 (by decide +kernel)
theorem mass41_5 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 32610 45 :=
  (MassTree.append (MassTree.append (MassTree.append mass41_5_320 (MassTree.append mass41_5_324 mass41_5_328)) (MassTree.append mass41_5_332 (MassTree.append mass41_5_336 mass41_5_340))) (MassTree.append (MassTree.append mass41_5_344 (MassTree.append mass41_5_348 mass41_5_352)) (MassTree.append mass41_5_356 (MassTree.append mass41_5_360 mass41_5_364))))
end Inaba13.Fast
