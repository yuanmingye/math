import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R781
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass12_1_120 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3281 8 := .batch 3281 8 (by decide +kernel)
theorem mass12_1_128 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3289 8 := .batch 3289 8 (by decide +kernel)
theorem mass12_1_136 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3297 8 := .batch 3297 8 (by decide +kernel)
theorem mass12_1_144 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3305 8 := .batch 3305 8 (by decide +kernel)
theorem mass12_1_152 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3313 8 := .batch 3313 8 (by decide +kernel)
theorem mass12_1_160 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3321 8 := .batch 3321 8 (by decide +kernel)
theorem mass12_1_168 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3329 8 := .batch 3329 8 (by decide +kernel)
theorem mass12_1_176 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3337 8 := .batch 3337 8 (by decide +kernel)
theorem mass12_1_184 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3345 8 := .batch 3345 8 (by decide +kernel)
theorem mass12_1_192 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3353 8 := .batch 3353 8 (by decide +kernel)
theorem mass12_1_200 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3361 8 := .batch 3361 8 (by decide +kernel)
theorem mass12_1_208 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3369 8 := .batch 3369 8 (by decide +kernel)
theorem mass12_1_216 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3377 8 := .batch 3377 8 (by decide +kernel)
theorem mass12_1_224 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3385 8 := .batch 3385 8 (by decide +kernel)
theorem mass12_1_232 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3393 8 := .batch 3393 8 (by decide +kernel)
theorem mass12_1 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3281 120 :=
  (MassTree.append (MassTree.append (MassTree.append mass12_1_120 (MassTree.append mass12_1_128 mass12_1_136)) (MassTree.append (MassTree.append mass12_1_144 mass12_1_152) (MassTree.append mass12_1_160 mass12_1_168))) (MassTree.append (MassTree.append (MassTree.append mass12_1_176 mass12_1_184) (MassTree.append mass12_1_192 mass12_1_200)) (MassTree.append (MassTree.append mass12_1_208 mass12_1_216) (MassTree.append mass12_1_224 mass12_1_232))))
end Inaba13.Fast
