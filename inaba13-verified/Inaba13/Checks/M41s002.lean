import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1463
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass41_2_128 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31650 4 := .batch 31650 4 (by decide +kernel)
theorem mass41_2_132 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31670 4 := .batch 31670 4 (by decide +kernel)
theorem mass41_2_136 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31690 4 := .batch 31690 4 (by decide +kernel)
theorem mass41_2_140 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31710 4 := .batch 31710 4 (by decide +kernel)
theorem mass41_2_144 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31730 4 := .batch 31730 4 (by decide +kernel)
theorem mass41_2_148 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31750 4 := .batch 31750 4 (by decide +kernel)
theorem mass41_2_152 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31770 4 := .batch 31770 4 (by decide +kernel)
theorem mass41_2_156 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31790 4 := .batch 31790 4 (by decide +kernel)
theorem mass41_2_160 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31810 4 := .batch 31810 4 (by decide +kernel)
theorem mass41_2_164 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31830 4 := .batch 31830 4 (by decide +kernel)
theorem mass41_2_168 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31850 4 := .batch 31850 4 (by decide +kernel)
theorem mass41_2_172 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31870 4 := .batch 31870 4 (by decide +kernel)
theorem mass41_2_176 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31890 4 := .batch 31890 4 (by decide +kernel)
theorem mass41_2_180 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31910 4 := .batch 31910 4 (by decide +kernel)
theorem mass41_2_184 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31930 4 := .batch 31930 4 (by decide +kernel)
theorem mass41_2_188 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31950 4 := .batch 31950 4 (by decide +kernel)
theorem mass41_2 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31650 64 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass41_2_128 mass41_2_132) (MassTree.append mass41_2_136 mass41_2_140)) (MassTree.append (MassTree.append mass41_2_144 mass41_2_148) (MassTree.append mass41_2_152 mass41_2_156))) (MassTree.append (MassTree.append (MassTree.append mass41_2_160 mass41_2_164) (MassTree.append mass41_2_168 mass41_2_172)) (MassTree.append (MassTree.append mass41_2_176 mass41_2_180) (MassTree.append mass41_2_184 mass41_2_188))))
end Inaba13.Fast
