import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1012
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass28_0_0 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8321 6 := .batch 8321 6 (by decide +kernel)
theorem mass28_0_6 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8339 6 := .batch 8339 6 (by decide +kernel)
theorem mass28_0_12 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8357 6 := .batch 8357 6 (by decide +kernel)
theorem mass28_0_18 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8375 6 := .batch 8375 6 (by decide +kernel)
theorem mass28_0_24 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8393 6 := .batch 8393 6 (by decide +kernel)
theorem mass28_0_30 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8411 6 := .batch 8411 6 (by decide +kernel)
theorem mass28_0_36 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8429 6 := .batch 8429 6 (by decide +kernel)
theorem mass28_0_42 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8447 6 := .batch 8447 6 (by decide +kernel)
theorem mass28_0_48 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8465 6 := .batch 8465 6 (by decide +kernel)
theorem mass28_0_54 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8483 6 := .batch 8483 6 (by decide +kernel)
theorem mass28_0_60 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8501 6 := .batch 8501 6 (by decide +kernel)
theorem mass28_0_66 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8519 6 := .batch 8519 6 (by decide +kernel)
theorem mass28_0_72 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8537 6 := .batch 8537 6 (by decide +kernel)
theorem mass28_0_78 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8555 6 := .batch 8555 6 (by decide +kernel)
theorem mass28_0_84 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8573 6 := .batch 8573 6 (by decide +kernel)
theorem mass28_0 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8321 90 :=
  (MassTree.append (MassTree.append (MassTree.append mass28_0_0 (MassTree.append mass28_0_6 mass28_0_12)) (MassTree.append (MassTree.append mass28_0_18 mass28_0_24) (MassTree.append mass28_0_30 mass28_0_36))) (MassTree.append (MassTree.append (MassTree.append mass28_0_42 mass28_0_48) (MassTree.append mass28_0_54 mass28_0_60)) (MassTree.append (MassTree.append mass28_0_66 mass28_0_72) (MassTree.append mass28_0_78 mass28_0_84))))
end Inaba13.Fast
