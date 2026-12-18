import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1138
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass37_2_160 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24514 5 := .batch 24514 5 (by decide +kernel)
theorem mass37_2_165 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24539 5 := .batch 24539 5 (by decide +kernel)
theorem mass37_2_170 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24564 5 := .batch 24564 5 (by decide +kernel)
theorem mass37_2_175 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24589 5 := .batch 24589 5 (by decide +kernel)
theorem mass37_2_180 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24614 5 := .batch 24614 5 (by decide +kernel)
theorem mass37_2_185 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24639 5 := .batch 24639 5 (by decide +kernel)
theorem mass37_2_190 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24664 5 := .batch 24664 5 (by decide +kernel)
theorem mass37_2_195 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24689 5 := .batch 24689 5 (by decide +kernel)
theorem mass37_2_200 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24714 5 := .batch 24714 5 (by decide +kernel)
theorem mass37_2_205 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24739 5 := .batch 24739 5 (by decide +kernel)
theorem mass37_2_210 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24764 5 := .batch 24764 5 (by decide +kernel)
theorem mass37_2_215 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24789 5 := .batch 24789 5 (by decide +kernel)
theorem mass37_2_220 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24814 5 := .batch 24814 5 (by decide +kernel)
theorem mass37_2_225 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24839 5 := .batch 24839 5 (by decide +kernel)
theorem mass37_2_230 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24864 5 := .batch 24864 5 (by decide +kernel)
theorem mass37_2_235 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24889 5 := .batch 24889 5 (by decide +kernel)
theorem mass37_2 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24514 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass37_2_160 mass37_2_165) (MassTree.append mass37_2_170 mass37_2_175)) (MassTree.append (MassTree.append mass37_2_180 mass37_2_185) (MassTree.append mass37_2_190 mass37_2_195))) (MassTree.append (MassTree.append (MassTree.append mass37_2_200 mass37_2_205) (MassTree.append mass37_2_210 mass37_2_215)) (MassTree.append (MassTree.append mass37_2_220 mass37_2_225) (MassTree.append mass37_2_230 mass37_2_235))))
end Inaba13.Fast
