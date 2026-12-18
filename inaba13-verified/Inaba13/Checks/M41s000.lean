import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1463
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass41_0_0 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31010 4 := .batch 31010 4 (by decide +kernel)
theorem mass41_0_4 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31030 4 := .batch 31030 4 (by decide +kernel)
theorem mass41_0_8 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31050 4 := .batch 31050 4 (by decide +kernel)
theorem mass41_0_12 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31070 4 := .batch 31070 4 (by decide +kernel)
theorem mass41_0_16 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31090 4 := .batch 31090 4 (by decide +kernel)
theorem mass41_0_20 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31110 4 := .batch 31110 4 (by decide +kernel)
theorem mass41_0_24 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31130 4 := .batch 31130 4 (by decide +kernel)
theorem mass41_0_28 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31150 4 := .batch 31150 4 (by decide +kernel)
theorem mass41_0_32 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31170 4 := .batch 31170 4 (by decide +kernel)
theorem mass41_0_36 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31190 4 := .batch 31190 4 (by decide +kernel)
theorem mass41_0_40 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31210 4 := .batch 31210 4 (by decide +kernel)
theorem mass41_0_44 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31230 4 := .batch 31230 4 (by decide +kernel)
theorem mass41_0_48 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31250 4 := .batch 31250 4 (by decide +kernel)
theorem mass41_0_52 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31270 4 := .batch 31270 4 (by decide +kernel)
theorem mass41_0_56 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31290 4 := .batch 31290 4 (by decide +kernel)
theorem mass41_0_60 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31310 4 := .batch 31310 4 (by decide +kernel)
theorem mass41_0 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31010 64 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass41_0_0 mass41_0_4) (MassTree.append mass41_0_8 mass41_0_12)) (MassTree.append (MassTree.append mass41_0_16 mass41_0_20) (MassTree.append mass41_0_24 mass41_0_28))) (MassTree.append (MassTree.append (MassTree.append mass41_0_32 mass41_0_36) (MassTree.append mass41_0_40 mass41_0_44)) (MassTree.append (MassTree.append mass41_0_48 mass41_0_52) (MassTree.append mass41_0_56 mass41_0_60))))
end Inaba13.Fast
