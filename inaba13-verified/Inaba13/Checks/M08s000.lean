import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R485
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass8_0_0 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1872 12 := .batch 1872 12 (by decide +kernel)
theorem mass8_0_12 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1884 12 := .batch 1884 12 (by decide +kernel)
theorem mass8_0_24 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1896 12 := .batch 1896 12 (by decide +kernel)
theorem mass8_0_36 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1908 12 := .batch 1908 12 (by decide +kernel)
theorem mass8_0_48 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1920 12 := .batch 1920 12 (by decide +kernel)
theorem mass8_0_60 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1932 12 := .batch 1932 12 (by decide +kernel)
theorem mass8_0_72 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1944 12 := .batch 1944 12 (by decide +kernel)
theorem mass8_0_84 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1956 12 := .batch 1956 12 (by decide +kernel)
theorem mass8_0_96 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1968 12 := .batch 1968 12 (by decide +kernel)
theorem mass8_0_108 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1980 12 := .batch 1980 12 (by decide +kernel)
theorem mass8_0_120 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1992 12 := .batch 1992 12 (by decide +kernel)
theorem mass8_0_132 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2004 12 := .batch 2004 12 (by decide +kernel)
theorem mass8_0_144 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2016 12 := .batch 2016 12 (by decide +kernel)
theorem mass8_0_156 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2028 12 := .batch 2028 12 (by decide +kernel)
theorem mass8_0_168 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2040 12 := .batch 2040 12 (by decide +kernel)
theorem mass8_0_180 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 2052 12 := .batch 2052 12 (by decide +kernel)
theorem mass8_0 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1872 192 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass8_0_0 mass8_0_12) (MassTree.append mass8_0_24 mass8_0_36)) (MassTree.append (MassTree.append mass8_0_48 mass8_0_60) (MassTree.append mass8_0_72 mass8_0_84))) (MassTree.append (MassTree.append (MassTree.append mass8_0_96 mass8_0_108) (MassTree.append mass8_0_120 mass8_0_132)) (MassTree.append (MassTree.append mass8_0_144 mass8_0_156) (MassTree.append mass8_0_168 mass8_0_180))))
end Inaba13.Fast
