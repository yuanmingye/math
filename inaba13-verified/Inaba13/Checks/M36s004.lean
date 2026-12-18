import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1057
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass36_4_340 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23590 5 := .batch 23590 5 (by decide +kernel)
theorem mass36_4_345 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23615 5 := .batch 23615 5 (by decide +kernel)
theorem mass36_4_350 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23640 5 := .batch 23640 5 (by decide +kernel)
theorem mass36_4_355 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23665 5 := .batch 23665 5 (by decide +kernel)
theorem mass36_4_360 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23690 5 := .batch 23690 5 (by decide +kernel)
theorem mass36_4 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23590 25 :=
  (MassTree.append (MassTree.append mass36_4_340 mass36_4_345) (MassTree.append mass36_4_350 (MassTree.append mass36_4_355 mass36_4_360)))
end Inaba13.Fast
