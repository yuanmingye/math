import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R391
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass6_1_240 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1638 15 := .batch 1638 15 (by decide +kernel)
theorem mass6_1_255 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1653 15 := .batch 1653 15 (by decide +kernel)
theorem mass6_1_270 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1668 15 := .batch 1668 15 (by decide +kernel)
theorem mass6_1_285 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1683 15 := .batch 1683 15 (by decide +kernel)
theorem mass6_1_300 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1698 15 := .batch 1698 15 (by decide +kernel)
theorem mass6_1_315 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1713 15 := .batch 1713 15 (by decide +kernel)
theorem mass6_1_330 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1728 15 := .batch 1728 15 (by decide +kernel)
theorem mass6_1_345 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1743 15 := .batch 1743 15 (by decide +kernel)
theorem mass6_1_360 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1758 6 := .batch 1758 6 (by decide +kernel)
theorem mass6_1 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1638 126 :=
  (MassTree.append (MassTree.append (MassTree.append mass6_1_240 mass6_1_255) (MassTree.append mass6_1_270 mass6_1_285)) (MassTree.append (MassTree.append mass6_1_300 mass6_1_315) (MassTree.append mass6_1_330 (MassTree.append mass6_1_345 mass6_1_360))))
end Inaba13.Fast
