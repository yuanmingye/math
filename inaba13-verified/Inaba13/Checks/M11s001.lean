import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R700
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass11_1_128 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2924 8 := .batch 2924 8 (by decide +kernel)
theorem mass11_1_136 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2932 8 := .batch 2932 8 (by decide +kernel)
theorem mass11_1_144 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2940 8 := .batch 2940 8 (by decide +kernel)
theorem mass11_1_152 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2948 8 := .batch 2948 8 (by decide +kernel)
theorem mass11_1_160 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2956 8 := .batch 2956 8 (by decide +kernel)
theorem mass11_1_168 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2964 8 := .batch 2964 8 (by decide +kernel)
theorem mass11_1_176 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2972 8 := .batch 2972 8 (by decide +kernel)
theorem mass11_1_184 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2980 8 := .batch 2980 8 (by decide +kernel)
theorem mass11_1_192 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2988 8 := .batch 2988 8 (by decide +kernel)
theorem mass11_1_200 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2996 8 := .batch 2996 8 (by decide +kernel)
theorem mass11_1_208 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3004 8 := .batch 3004 8 (by decide +kernel)
theorem mass11_1_216 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3012 8 := .batch 3012 8 (by decide +kernel)
theorem mass11_1_224 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3020 8 := .batch 3020 8 (by decide +kernel)
theorem mass11_1_232 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3028 8 := .batch 3028 8 (by decide +kernel)
theorem mass11_1_240 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3036 8 := .batch 3036 8 (by decide +kernel)
theorem mass11_1_248 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 3044 8 := .batch 3044 8 (by decide +kernel)
theorem mass11_1 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2924 128 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass11_1_128 mass11_1_136) (MassTree.append mass11_1_144 mass11_1_152)) (MassTree.append (MassTree.append mass11_1_160 mass11_1_168) (MassTree.append mass11_1_176 mass11_1_184))) (MassTree.append (MassTree.append (MassTree.append mass11_1_192 mass11_1_200) (MassTree.append mass11_1_208 mass11_1_216)) (MassTree.append (MassTree.append mass11_1_224 mass11_1_232) (MassTree.append mass11_1_240 mass11_1_248))))
end Inaba13.Fast
