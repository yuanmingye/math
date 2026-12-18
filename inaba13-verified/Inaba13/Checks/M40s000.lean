import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1382
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass40_0_0 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29186 4 := .batch 29186 4 (by decide +kernel)
theorem mass40_0_4 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29206 4 := .batch 29206 4 (by decide +kernel)
theorem mass40_0_8 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29226 4 := .batch 29226 4 (by decide +kernel)
theorem mass40_0_12 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29246 4 := .batch 29246 4 (by decide +kernel)
theorem mass40_0_16 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29266 4 := .batch 29266 4 (by decide +kernel)
theorem mass40_0_20 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29286 4 := .batch 29286 4 (by decide +kernel)
theorem mass40_0_24 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29306 4 := .batch 29306 4 (by decide +kernel)
theorem mass40_0_28 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29326 4 := .batch 29326 4 (by decide +kernel)
theorem mass40_0_32 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29346 4 := .batch 29346 4 (by decide +kernel)
theorem mass40_0_36 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29366 4 := .batch 29366 4 (by decide +kernel)
theorem mass40_0_40 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29386 4 := .batch 29386 4 (by decide +kernel)
theorem mass40_0_44 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29406 4 := .batch 29406 4 (by decide +kernel)
theorem mass40_0_48 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29426 4 := .batch 29426 4 (by decide +kernel)
theorem mass40_0_52 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29446 4 := .batch 29446 4 (by decide +kernel)
theorem mass40_0_56 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29466 4 := .batch 29466 4 (by decide +kernel)
theorem mass40_0_60 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29486 4 := .batch 29486 4 (by decide +kernel)
theorem mass40_0_64 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29506 4 := .batch 29506 4 (by decide +kernel)
theorem mass40_0 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29186 68 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass40_0_0 mass40_0_4) (MassTree.append mass40_0_8 mass40_0_12)) (MassTree.append (MassTree.append mass40_0_16 mass40_0_20) (MassTree.append mass40_0_24 mass40_0_28))) (MassTree.append (MassTree.append (MassTree.append mass40_0_32 mass40_0_36) (MassTree.append mass40_0_40 mass40_0_44)) (MassTree.append (MassTree.append mass40_0_48 mass40_0_52) (MassTree.append mass40_0_56 (MassTree.append mass40_0_60 mass40_0_64)))))
end Inaba13.Fast
