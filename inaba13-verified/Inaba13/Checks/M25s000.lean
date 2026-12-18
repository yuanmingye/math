import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R736
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass25_0_0 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5825 8 := .batch 5825 8 (by decide +kernel)
theorem mass25_0_8 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5849 8 := .batch 5849 8 (by decide +kernel)
theorem mass25_0_16 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5873 8 := .batch 5873 8 (by decide +kernel)
theorem mass25_0_24 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5897 8 := .batch 5897 8 (by decide +kernel)
theorem mass25_0_32 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5921 8 := .batch 5921 8 (by decide +kernel)
theorem mass25_0_40 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5945 8 := .batch 5945 8 (by decide +kernel)
theorem mass25_0_48 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5969 8 := .batch 5969 8 (by decide +kernel)
theorem mass25_0_56 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5993 8 := .batch 5993 8 (by decide +kernel)
theorem mass25_0_64 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6017 8 := .batch 6017 8 (by decide +kernel)
theorem mass25_0_72 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6041 8 := .batch 6041 8 (by decide +kernel)
theorem mass25_0_80 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6065 8 := .batch 6065 8 (by decide +kernel)
theorem mass25_0_88 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6089 8 := .batch 6089 8 (by decide +kernel)
theorem mass25_0_96 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6113 8 := .batch 6113 8 (by decide +kernel)
theorem mass25_0_104 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6137 8 := .batch 6137 8 (by decide +kernel)
theorem mass25_0_112 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6161 8 := .batch 6161 8 (by decide +kernel)
theorem mass25_0_120 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6185 8 := .batch 6185 8 (by decide +kernel)
theorem mass25_0 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5825 128 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass25_0_0 mass25_0_8) (MassTree.append mass25_0_16 mass25_0_24)) (MassTree.append (MassTree.append mass25_0_32 mass25_0_40) (MassTree.append mass25_0_48 mass25_0_56))) (MassTree.append (MassTree.append (MassTree.append mass25_0_64 mass25_0_72) (MassTree.append mass25_0_80 mass25_0_88)) (MassTree.append (MassTree.append mass25_0_96 mass25_0_104) (MassTree.append mass25_0_112 mass25_0_120))))
end Inaba13.Fast
