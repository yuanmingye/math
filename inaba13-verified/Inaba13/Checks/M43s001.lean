import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1626
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass43_1_57 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34943 3 := .batch 34943 3 (by decide +kernel)
theorem mass43_1_60 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34958 3 := .batch 34958 3 (by decide +kernel)
theorem mass43_1_63 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34973 3 := .batch 34973 3 (by decide +kernel)
theorem mass43_1_66 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34988 3 := .batch 34988 3 (by decide +kernel)
theorem mass43_1_69 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35003 3 := .batch 35003 3 (by decide +kernel)
theorem mass43_1_72 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35018 3 := .batch 35018 3 (by decide +kernel)
theorem mass43_1_75 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35033 3 := .batch 35033 3 (by decide +kernel)
theorem mass43_1_78 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35048 3 := .batch 35048 3 (by decide +kernel)
theorem mass43_1_81 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35063 3 := .batch 35063 3 (by decide +kernel)
theorem mass43_1_84 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35078 3 := .batch 35078 3 (by decide +kernel)
theorem mass43_1_87 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35093 3 := .batch 35093 3 (by decide +kernel)
theorem mass43_1_90 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35108 3 := .batch 35108 3 (by decide +kernel)
theorem mass43_1_93 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35123 3 := .batch 35123 3 (by decide +kernel)
theorem mass43_1_96 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35138 3 := .batch 35138 3 (by decide +kernel)
theorem mass43_1_99 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35153 3 := .batch 35153 3 (by decide +kernel)
theorem mass43_1_102 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35168 3 := .batch 35168 3 (by decide +kernel)
theorem mass43_1_105 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35183 3 := .batch 35183 3 (by decide +kernel)
theorem mass43_1_108 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35198 3 := .batch 35198 3 (by decide +kernel)
theorem mass43_1_111 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35213 3 := .batch 35213 3 (by decide +kernel)
theorem mass43_1 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34943 57 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass43_1_57 mass43_1_60) (MassTree.append mass43_1_63 mass43_1_66)) (MassTree.append (MassTree.append mass43_1_69 mass43_1_72) (MassTree.append mass43_1_75 (MassTree.append mass43_1_78 mass43_1_81)))) (MassTree.append (MassTree.append (MassTree.append mass43_1_84 mass43_1_87) (MassTree.append mass43_1_90 (MassTree.append mass43_1_93 mass43_1_96))) (MassTree.append (MassTree.append mass43_1_99 mass43_1_102) (MassTree.append mass43_1_105 (MassTree.append mass43_1_108 mass43_1_111)))))
end Inaba13.Fast
