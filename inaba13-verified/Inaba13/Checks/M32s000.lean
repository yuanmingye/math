import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R732
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass32_0_0 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14594 8 := .batch 14594 8 (by decide +kernel)
theorem mass32_0_8 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14634 8 := .batch 14634 8 (by decide +kernel)
theorem mass32_0_16 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14674 8 := .batch 14674 8 (by decide +kernel)
theorem mass32_0_24 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14714 8 := .batch 14714 8 (by decide +kernel)
theorem mass32_0_32 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14754 8 := .batch 14754 8 (by decide +kernel)
theorem mass32_0_40 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14794 8 := .batch 14794 8 (by decide +kernel)
theorem mass32_0_48 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14834 8 := .batch 14834 8 (by decide +kernel)
theorem mass32_0_56 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14874 8 := .batch 14874 8 (by decide +kernel)
theorem mass32_0_64 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14914 8 := .batch 14914 8 (by decide +kernel)
theorem mass32_0_72 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14954 8 := .batch 14954 8 (by decide +kernel)
theorem mass32_0_80 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14994 8 := .batch 14994 8 (by decide +kernel)
theorem mass32_0_88 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15034 8 := .batch 15034 8 (by decide +kernel)
theorem mass32_0_96 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15074 8 := .batch 15074 8 (by decide +kernel)
theorem mass32_0_104 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15114 8 := .batch 15114 8 (by decide +kernel)
theorem mass32_0_112 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15154 8 := .batch 15154 8 (by decide +kernel)
theorem mass32_0_120 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 15194 8 := .batch 15194 8 (by decide +kernel)
theorem mass32_0 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14594 128 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass32_0_0 mass32_0_8) (MassTree.append mass32_0_16 mass32_0_24)) (MassTree.append (MassTree.append mass32_0_32 mass32_0_40) (MassTree.append mass32_0_48 mass32_0_56))) (MassTree.append (MassTree.append (MassTree.append mass32_0_64 mass32_0_72) (MassTree.append mass32_0_80 mass32_0_88)) (MassTree.append (MassTree.append mass32_0_96 mass32_0_104) (MassTree.append mass32_0_112 mass32_0_120))))
end Inaba13.Fast
