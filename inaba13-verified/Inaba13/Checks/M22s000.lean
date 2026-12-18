import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R506
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass22_0_0 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4161 12 := .batch 4161 12 (by decide +kernel)
theorem mass22_0_12 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4197 12 := .batch 4197 12 (by decide +kernel)
theorem mass22_0_24 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4233 12 := .batch 4233 12 (by decide +kernel)
theorem mass22_0_36 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4269 12 := .batch 4269 12 (by decide +kernel)
theorem mass22_0_48 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4305 12 := .batch 4305 12 (by decide +kernel)
theorem mass22_0_60 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4341 12 := .batch 4341 12 (by decide +kernel)
theorem mass22_0_72 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4377 12 := .batch 4377 12 (by decide +kernel)
theorem mass22_0_84 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4413 12 := .batch 4413 12 (by decide +kernel)
theorem mass22_0_96 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4449 12 := .batch 4449 12 (by decide +kernel)
theorem mass22_0_108 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4485 12 := .batch 4485 12 (by decide +kernel)
theorem mass22_0_120 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4521 12 := .batch 4521 12 (by decide +kernel)
theorem mass22_0_132 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4557 7 := .batch 4557 7 (by decide +kernel)
theorem mass22_0 : MassTree weights3 832 3 rx506 ry506 1012 10295784400 4161 139 :=
  (MassTree.append (MassTree.append (MassTree.append mass22_0_0 (MassTree.append mass22_0_12 mass22_0_24)) (MassTree.append mass22_0_36 (MassTree.append mass22_0_48 mass22_0_60))) (MassTree.append (MassTree.append mass22_0_72 (MassTree.append mass22_0_84 mass22_0_96)) (MassTree.append mass22_0_108 (MassTree.append mass22_0_120 mass22_0_132))))
end Inaba13.Fast
