import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1626
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass43_3_171 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35513 3 := .batch 35513 3 (by decide +kernel)
theorem mass43_3_174 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35528 3 := .batch 35528 3 (by decide +kernel)
theorem mass43_3_177 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35543 3 := .batch 35543 3 (by decide +kernel)
theorem mass43_3_180 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35558 3 := .batch 35558 3 (by decide +kernel)
theorem mass43_3_183 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35573 3 := .batch 35573 3 (by decide +kernel)
theorem mass43_3_186 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35588 3 := .batch 35588 3 (by decide +kernel)
theorem mass43_3_189 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35603 3 := .batch 35603 3 (by decide +kernel)
theorem mass43_3_192 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35618 3 := .batch 35618 3 (by decide +kernel)
theorem mass43_3_195 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35633 3 := .batch 35633 3 (by decide +kernel)
theorem mass43_3_198 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35648 3 := .batch 35648 3 (by decide +kernel)
theorem mass43_3_201 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35663 3 := .batch 35663 3 (by decide +kernel)
theorem mass43_3_204 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35678 3 := .batch 35678 3 (by decide +kernel)
theorem mass43_3_207 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35693 3 := .batch 35693 3 (by decide +kernel)
theorem mass43_3_210 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35708 3 := .batch 35708 3 (by decide +kernel)
theorem mass43_3_213 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35723 3 := .batch 35723 3 (by decide +kernel)
theorem mass43_3_216 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35738 3 := .batch 35738 3 (by decide +kernel)
theorem mass43_3_219 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35753 3 := .batch 35753 3 (by decide +kernel)
theorem mass43_3_222 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35768 3 := .batch 35768 3 (by decide +kernel)
theorem mass43_3_225 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35783 3 := .batch 35783 3 (by decide +kernel)
theorem mass43_3 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35513 57 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass43_3_171 mass43_3_174) (MassTree.append mass43_3_177 mass43_3_180)) (MassTree.append (MassTree.append mass43_3_183 mass43_3_186) (MassTree.append mass43_3_189 (MassTree.append mass43_3_192 mass43_3_195)))) (MassTree.append (MassTree.append (MassTree.append mass43_3_198 mass43_3_201) (MassTree.append mass43_3_204 (MassTree.append mass43_3_207 mass43_3_210))) (MassTree.append (MassTree.append mass43_3_213 mass43_3_216) (MassTree.append mass43_3_219 (MassTree.append mass43_3_222 mass43_3_225)))))
end Inaba13.Fast
