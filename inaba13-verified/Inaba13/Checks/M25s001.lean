import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R736
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass25_1_128 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6209 8 := .batch 6209 8 (by decide +kernel)
theorem mass25_1_136 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6233 8 := .batch 6233 8 (by decide +kernel)
theorem mass25_1_144 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6257 8 := .batch 6257 8 (by decide +kernel)
theorem mass25_1_152 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6281 8 := .batch 6281 8 (by decide +kernel)
theorem mass25_1_160 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6305 8 := .batch 6305 8 (by decide +kernel)
theorem mass25_1_168 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6329 8 := .batch 6329 8 (by decide +kernel)
theorem mass25_1_176 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6353 8 := .batch 6353 8 (by decide +kernel)
theorem mass25_1_184 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6377 8 := .batch 6377 8 (by decide +kernel)
theorem mass25_1_192 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6401 8 := .batch 6401 8 (by decide +kernel)
theorem mass25_1_200 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6425 8 := .batch 6425 8 (by decide +kernel)
theorem mass25_1_208 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6449 8 := .batch 6449 8 (by decide +kernel)
theorem mass25_1_216 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6473 8 := .batch 6473 8 (by decide +kernel)
theorem mass25_1_224 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6497 8 := .batch 6497 8 (by decide +kernel)
theorem mass25_1_232 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6521 8 := .batch 6521 8 (by decide +kernel)
theorem mass25_1_240 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6545 8 := .batch 6545 8 (by decide +kernel)
theorem mass25_1_248 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6569 8 := .batch 6569 8 (by decide +kernel)
theorem mass25_1 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6209 128 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass25_1_128 mass25_1_136) (MassTree.append mass25_1_144 mass25_1_152)) (MassTree.append (MassTree.append mass25_1_160 mass25_1_168) (MassTree.append mass25_1_176 mass25_1_184))) (MassTree.append (MassTree.append (MassTree.append mass25_1_192 mass25_1_200) (MassTree.append mass25_1_208 mass25_1_216)) (MassTree.append (MassTree.append mass25_1_224 mass25_1_232) (MassTree.append mass25_1_240 mass25_1_248))))
end Inaba13.Fast
