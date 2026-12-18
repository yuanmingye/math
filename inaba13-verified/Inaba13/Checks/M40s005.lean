import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1382
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass40_5_340 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30886 4 := .batch 30886 4 (by decide +kernel)
theorem mass40_5_344 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30906 4 := .batch 30906 4 (by decide +kernel)
theorem mass40_5_348 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30926 4 := .batch 30926 4 (by decide +kernel)
theorem mass40_5_352 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30946 4 := .batch 30946 4 (by decide +kernel)
theorem mass40_5_356 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30966 4 := .batch 30966 4 (by decide +kernel)
theorem mass40_5_360 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30986 4 := .batch 30986 4 (by decide +kernel)
theorem mass40_5_364 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 31006 1 := .batch 31006 1 (by decide +kernel)
theorem mass40_5 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30886 25 :=
  (MassTree.append (MassTree.append mass40_5_340 (MassTree.append mass40_5_344 mass40_5_348)) (MassTree.append (MassTree.append mass40_5_352 mass40_5_356) (MassTree.append mass40_5_360 mass40_5_364)))
end Inaba13.Fast
