import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R781
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass12_2_240 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3401 8 := .batch 3401 8 (by decide +kernel)
theorem mass12_2_248 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3409 8 := .batch 3409 8 (by decide +kernel)
theorem mass12_2_256 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3417 8 := .batch 3417 8 (by decide +kernel)
theorem mass12_2_264 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3425 8 := .batch 3425 8 (by decide +kernel)
theorem mass12_2_272 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3433 8 := .batch 3433 8 (by decide +kernel)
theorem mass12_2_280 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3441 8 := .batch 3441 8 (by decide +kernel)
theorem mass12_2_288 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3449 8 := .batch 3449 8 (by decide +kernel)
theorem mass12_2_296 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3457 8 := .batch 3457 8 (by decide +kernel)
theorem mass12_2_304 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3465 8 := .batch 3465 8 (by decide +kernel)
theorem mass12_2_312 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3473 8 := .batch 3473 8 (by decide +kernel)
theorem mass12_2_320 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3481 8 := .batch 3481 8 (by decide +kernel)
theorem mass12_2_328 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3489 8 := .batch 3489 8 (by decide +kernel)
theorem mass12_2_336 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3497 8 := .batch 3497 8 (by decide +kernel)
theorem mass12_2_344 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3505 8 := .batch 3505 8 (by decide +kernel)
theorem mass12_2_352 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3513 8 := .batch 3513 8 (by decide +kernel)
theorem mass12_2 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3401 120 :=
  (MassTree.append (MassTree.append (MassTree.append mass12_2_240 (MassTree.append mass12_2_248 mass12_2_256)) (MassTree.append (MassTree.append mass12_2_264 mass12_2_272) (MassTree.append mass12_2_280 mass12_2_288))) (MassTree.append (MassTree.append (MassTree.append mass12_2_296 mass12_2_304) (MassTree.append mass12_2_312 mass12_2_320)) (MassTree.append (MassTree.append mass12_2_328 mass12_2_336) (MassTree.append mass12_2_344 mass12_2_352))))
end Inaba13.Fast
