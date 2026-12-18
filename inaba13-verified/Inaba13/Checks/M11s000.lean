import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R700
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass11_0_0 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2796 8 := .batch 2796 8 (by decide +kernel)
theorem mass11_0_8 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2804 8 := .batch 2804 8 (by decide +kernel)
theorem mass11_0_16 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2812 8 := .batch 2812 8 (by decide +kernel)
theorem mass11_0_24 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2820 8 := .batch 2820 8 (by decide +kernel)
theorem mass11_0_32 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2828 8 := .batch 2828 8 (by decide +kernel)
theorem mass11_0_40 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2836 8 := .batch 2836 8 (by decide +kernel)
theorem mass11_0_48 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2844 8 := .batch 2844 8 (by decide +kernel)
theorem mass11_0_56 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2852 8 := .batch 2852 8 (by decide +kernel)
theorem mass11_0_64 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2860 8 := .batch 2860 8 (by decide +kernel)
theorem mass11_0_72 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2868 8 := .batch 2868 8 (by decide +kernel)
theorem mass11_0_80 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2876 8 := .batch 2876 8 (by decide +kernel)
theorem mass11_0_88 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2884 8 := .batch 2884 8 (by decide +kernel)
theorem mass11_0_96 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2892 8 := .batch 2892 8 (by decide +kernel)
theorem mass11_0_104 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2900 8 := .batch 2900 8 (by decide +kernel)
theorem mass11_0_112 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2908 8 := .batch 2908 8 (by decide +kernel)
theorem mass11_0_120 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2916 8 := .batch 2916 8 (by decide +kernel)
theorem mass11_0 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2796 128 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass11_0_0 mass11_0_8) (MassTree.append mass11_0_16 mass11_0_24)) (MassTree.append (MassTree.append mass11_0_32 mass11_0_40) (MassTree.append mass11_0_48 mass11_0_56))) (MassTree.append (MassTree.append (MassTree.append mass11_0_64 mass11_0_72) (MassTree.append mass11_0_80 mass11_0_88)) (MassTree.append (MassTree.append mass11_0_96 mass11_0_104) (MassTree.append mass11_0_112 mass11_0_120))))
end Inaba13.Fast
