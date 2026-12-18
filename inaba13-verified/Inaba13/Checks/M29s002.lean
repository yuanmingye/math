import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1150
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass29_2_160 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9633 5 := .batch 9633 5 (by decide +kernel)
theorem mass29_2_165 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9648 5 := .batch 9648 5 (by decide +kernel)
theorem mass29_2_170 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9663 5 := .batch 9663 5 (by decide +kernel)
theorem mass29_2_175 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9678 5 := .batch 9678 5 (by decide +kernel)
theorem mass29_2_180 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9693 5 := .batch 9693 5 (by decide +kernel)
theorem mass29_2_185 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9708 5 := .batch 9708 5 (by decide +kernel)
theorem mass29_2_190 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9723 5 := .batch 9723 5 (by decide +kernel)
theorem mass29_2_195 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9738 5 := .batch 9738 5 (by decide +kernel)
theorem mass29_2_200 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9753 5 := .batch 9753 5 (by decide +kernel)
theorem mass29_2_205 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9768 5 := .batch 9768 5 (by decide +kernel)
theorem mass29_2_210 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9783 5 := .batch 9783 5 (by decide +kernel)
theorem mass29_2_215 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9798 5 := .batch 9798 5 (by decide +kernel)
theorem mass29_2_220 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9813 5 := .batch 9813 5 (by decide +kernel)
theorem mass29_2_225 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9828 5 := .batch 9828 5 (by decide +kernel)
theorem mass29_2_230 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9843 5 := .batch 9843 5 (by decide +kernel)
theorem mass29_2_235 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9858 5 := .batch 9858 5 (by decide +kernel)
theorem mass29_2 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9633 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass29_2_160 mass29_2_165) (MassTree.append mass29_2_170 mass29_2_175)) (MassTree.append (MassTree.append mass29_2_180 mass29_2_185) (MassTree.append mass29_2_190 mass29_2_195))) (MassTree.append (MassTree.append (MassTree.append mass29_2_200 mass29_2_205) (MassTree.append mass29_2_210 mass29_2_215)) (MassTree.append (MassTree.append mass29_2_220 mass29_2_225) (MassTree.append mass29_2_230 mass29_2_235))))
end Inaba13.Fast
