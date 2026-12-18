import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1012
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass28_2_180 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8861 6 := .batch 8861 6 (by decide +kernel)
theorem mass28_2_186 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8879 6 := .batch 8879 6 (by decide +kernel)
theorem mass28_2_192 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8897 6 := .batch 8897 6 (by decide +kernel)
theorem mass28_2_198 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8915 6 := .batch 8915 6 (by decide +kernel)
theorem mass28_2_204 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8933 6 := .batch 8933 6 (by decide +kernel)
theorem mass28_2_210 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8951 6 := .batch 8951 6 (by decide +kernel)
theorem mass28_2_216 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8969 6 := .batch 8969 6 (by decide +kernel)
theorem mass28_2_222 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8987 6 := .batch 8987 6 (by decide +kernel)
theorem mass28_2_228 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9005 6 := .batch 9005 6 (by decide +kernel)
theorem mass28_2_234 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9023 6 := .batch 9023 6 (by decide +kernel)
theorem mass28_2_240 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9041 6 := .batch 9041 6 (by decide +kernel)
theorem mass28_2_246 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9059 6 := .batch 9059 6 (by decide +kernel)
theorem mass28_2_252 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9077 6 := .batch 9077 6 (by decide +kernel)
theorem mass28_2_258 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9095 6 := .batch 9095 6 (by decide +kernel)
theorem mass28_2_264 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9113 6 := .batch 9113 6 (by decide +kernel)
theorem mass28_2 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8861 90 :=
  (MassTree.append (MassTree.append (MassTree.append mass28_2_180 (MassTree.append mass28_2_186 mass28_2_192)) (MassTree.append (MassTree.append mass28_2_198 mass28_2_204) (MassTree.append mass28_2_210 mass28_2_216))) (MassTree.append (MassTree.append (MassTree.append mass28_2_222 mass28_2_228) (MassTree.append mass28_2_234 mass28_2_240)) (MassTree.append (MassTree.append mass28_2_246 mass28_2_252) (MassTree.append mass28_2_258 mass28_2_264))))
end Inaba13.Fast
