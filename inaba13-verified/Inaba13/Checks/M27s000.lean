import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R920
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass27_0_0 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7489 6 := .batch 7489 6 (by decide +kernel)
theorem mass27_0_6 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7507 6 := .batch 7507 6 (by decide +kernel)
theorem mass27_0_12 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7525 6 := .batch 7525 6 (by decide +kernel)
theorem mass27_0_18 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7543 6 := .batch 7543 6 (by decide +kernel)
theorem mass27_0_24 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7561 6 := .batch 7561 6 (by decide +kernel)
theorem mass27_0_30 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7579 6 := .batch 7579 6 (by decide +kernel)
theorem mass27_0_36 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7597 6 := .batch 7597 6 (by decide +kernel)
theorem mass27_0_42 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7615 6 := .batch 7615 6 (by decide +kernel)
theorem mass27_0_48 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7633 6 := .batch 7633 6 (by decide +kernel)
theorem mass27_0_54 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7651 6 := .batch 7651 6 (by decide +kernel)
theorem mass27_0_60 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7669 6 := .batch 7669 6 (by decide +kernel)
theorem mass27_0_66 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7687 6 := .batch 7687 6 (by decide +kernel)
theorem mass27_0_72 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7705 6 := .batch 7705 6 (by decide +kernel)
theorem mass27_0_78 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7723 6 := .batch 7723 6 (by decide +kernel)
theorem mass27_0_84 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7741 6 := .batch 7741 6 (by decide +kernel)
theorem mass27_0_90 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7759 6 := .batch 7759 6 (by decide +kernel)
theorem mass27_0_96 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7777 6 := .batch 7777 6 (by decide +kernel)
theorem mass27_0 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7489 102 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass27_0_0 mass27_0_6) (MassTree.append mass27_0_12 mass27_0_18)) (MassTree.append (MassTree.append mass27_0_24 mass27_0_30) (MassTree.append mass27_0_36 mass27_0_42))) (MassTree.append (MassTree.append (MassTree.append mass27_0_48 mass27_0_54) (MassTree.append mass27_0_60 mass27_0_66)) (MassTree.append (MassTree.append mass27_0_72 mass27_0_78) (MassTree.append mass27_0_84 (MassTree.append mass27_0_90 mass27_0_96)))))
end Inaba13.Fast
