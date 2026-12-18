import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R216
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass3_0_0 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 729 28 := .batch 729 28 (by decide +kernel)
theorem mass3_0_28 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 757 28 := .batch 757 28 (by decide +kernel)
theorem mass3_0_56 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 785 28 := .batch 785 28 (by decide +kernel)
theorem mass3_0_84 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 813 28 := .batch 813 28 (by decide +kernel)
theorem mass3_0_112 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 841 28 := .batch 841 28 (by decide +kernel)
theorem mass3_0_140 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 869 28 := .batch 869 28 (by decide +kernel)
theorem mass3_0_168 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 897 28 := .batch 897 28 (by decide +kernel)
theorem mass3_0_196 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 925 28 := .batch 925 28 (by decide +kernel)
theorem mass3_0_224 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 953 20 := .batch 953 20 (by decide +kernel)
theorem mass3_0 : MassTree weights0 1216 1 rx216 ry216 432 4378104000 729 244 :=
  (MassTree.append (MassTree.append (MassTree.append mass3_0_0 mass3_0_28) (MassTree.append mass3_0_56 mass3_0_84)) (MassTree.append (MassTree.append mass3_0_112 mass3_0_140) (MassTree.append mass3_0_168 (MassTree.append mass3_0_196 mass3_0_224))))
end Inaba13.Fast
