import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R781
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass12_0_0 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3161 8 := .batch 3161 8 (by decide +kernel)
theorem mass12_0_8 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3169 8 := .batch 3169 8 (by decide +kernel)
theorem mass12_0_16 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3177 8 := .batch 3177 8 (by decide +kernel)
theorem mass12_0_24 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3185 8 := .batch 3185 8 (by decide +kernel)
theorem mass12_0_32 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3193 8 := .batch 3193 8 (by decide +kernel)
theorem mass12_0_40 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3201 8 := .batch 3201 8 (by decide +kernel)
theorem mass12_0_48 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3209 8 := .batch 3209 8 (by decide +kernel)
theorem mass12_0_56 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3217 8 := .batch 3217 8 (by decide +kernel)
theorem mass12_0_64 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3225 8 := .batch 3225 8 (by decide +kernel)
theorem mass12_0_72 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3233 8 := .batch 3233 8 (by decide +kernel)
theorem mass12_0_80 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3241 8 := .batch 3241 8 (by decide +kernel)
theorem mass12_0_88 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3249 8 := .batch 3249 8 (by decide +kernel)
theorem mass12_0_96 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3257 8 := .batch 3257 8 (by decide +kernel)
theorem mass12_0_104 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3265 8 := .batch 3265 8 (by decide +kernel)
theorem mass12_0_112 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3273 8 := .batch 3273 8 (by decide +kernel)
theorem mass12_0 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3161 120 :=
  (MassTree.append (MassTree.append (MassTree.append mass12_0_0 (MassTree.append mass12_0_8 mass12_0_16)) (MassTree.append (MassTree.append mass12_0_24 mass12_0_32) (MassTree.append mass12_0_40 mass12_0_48))) (MassTree.append (MassTree.append (MassTree.append mass12_0_56 mass12_0_64) (MassTree.append mass12_0_72 mass12_0_80)) (MassTree.append (MassTree.append mass12_0_88 mass12_0_96) (MassTree.append mass12_0_104 mass12_0_112))))
end Inaba13.Fast
