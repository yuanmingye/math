import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1012
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass28_1_90 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8591 6 := .batch 8591 6 (by decide +kernel)
theorem mass28_1_96 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8609 6 := .batch 8609 6 (by decide +kernel)
theorem mass28_1_102 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8627 6 := .batch 8627 6 (by decide +kernel)
theorem mass28_1_108 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8645 6 := .batch 8645 6 (by decide +kernel)
theorem mass28_1_114 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8663 6 := .batch 8663 6 (by decide +kernel)
theorem mass28_1_120 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8681 6 := .batch 8681 6 (by decide +kernel)
theorem mass28_1_126 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8699 6 := .batch 8699 6 (by decide +kernel)
theorem mass28_1_132 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8717 6 := .batch 8717 6 (by decide +kernel)
theorem mass28_1_138 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8735 6 := .batch 8735 6 (by decide +kernel)
theorem mass28_1_144 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8753 6 := .batch 8753 6 (by decide +kernel)
theorem mass28_1_150 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8771 6 := .batch 8771 6 (by decide +kernel)
theorem mass28_1_156 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8789 6 := .batch 8789 6 (by decide +kernel)
theorem mass28_1_162 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8807 6 := .batch 8807 6 (by decide +kernel)
theorem mass28_1_168 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8825 6 := .batch 8825 6 (by decide +kernel)
theorem mass28_1_174 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8843 6 := .batch 8843 6 (by decide +kernel)
theorem mass28_1 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8591 90 :=
  (MassTree.append (MassTree.append (MassTree.append mass28_1_90 (MassTree.append mass28_1_96 mass28_1_102)) (MassTree.append (MassTree.append mass28_1_108 mass28_1_114) (MassTree.append mass28_1_120 mass28_1_126))) (MassTree.append (MassTree.append (MassTree.append mass28_1_132 mass28_1_138) (MassTree.append mass28_1_144 mass28_1_150)) (MassTree.append (MassTree.append mass28_1_156 mass28_1_162) (MassTree.append mass28_1_168 mass28_1_174))))
end Inaba13.Fast
