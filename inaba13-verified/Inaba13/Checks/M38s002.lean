import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1219
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass38_2_150 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26288 5 := .batch 26288 5 (by decide +kernel)
theorem mass38_2_155 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26313 5 := .batch 26313 5 (by decide +kernel)
theorem mass38_2_160 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26338 5 := .batch 26338 5 (by decide +kernel)
theorem mass38_2_165 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26363 5 := .batch 26363 5 (by decide +kernel)
theorem mass38_2_170 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26388 5 := .batch 26388 5 (by decide +kernel)
theorem mass38_2_175 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26413 5 := .batch 26413 5 (by decide +kernel)
theorem mass38_2_180 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26438 5 := .batch 26438 5 (by decide +kernel)
theorem mass38_2_185 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26463 5 := .batch 26463 5 (by decide +kernel)
theorem mass38_2_190 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26488 5 := .batch 26488 5 (by decide +kernel)
theorem mass38_2_195 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26513 5 := .batch 26513 5 (by decide +kernel)
theorem mass38_2_200 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26538 5 := .batch 26538 5 (by decide +kernel)
theorem mass38_2_205 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26563 5 := .batch 26563 5 (by decide +kernel)
theorem mass38_2_210 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26588 5 := .batch 26588 5 (by decide +kernel)
theorem mass38_2_215 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26613 5 := .batch 26613 5 (by decide +kernel)
theorem mass38_2_220 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26638 5 := .batch 26638 5 (by decide +kernel)
theorem mass38_2 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26288 75 :=
  (MassTree.append (MassTree.append (MassTree.append mass38_2_150 (MassTree.append mass38_2_155 mass38_2_160)) (MassTree.append (MassTree.append mass38_2_165 mass38_2_170) (MassTree.append mass38_2_175 mass38_2_180))) (MassTree.append (MassTree.append (MassTree.append mass38_2_185 mass38_2_190) (MassTree.append mass38_2_195 mass38_2_200)) (MassTree.append (MassTree.append mass38_2_205 mass38_2_210) (MassTree.append mass38_2_215 mass38_2_220))))
end Inaba13.Fast
