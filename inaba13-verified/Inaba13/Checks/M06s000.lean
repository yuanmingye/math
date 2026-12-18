import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R391
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass6_0_0 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1398 15 := .batch 1398 15 (by decide +kernel)
theorem mass6_0_15 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1413 15 := .batch 1413 15 (by decide +kernel)
theorem mass6_0_30 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1428 15 := .batch 1428 15 (by decide +kernel)
theorem mass6_0_45 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1443 15 := .batch 1443 15 (by decide +kernel)
theorem mass6_0_60 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1458 15 := .batch 1458 15 (by decide +kernel)
theorem mass6_0_75 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1473 15 := .batch 1473 15 (by decide +kernel)
theorem mass6_0_90 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1488 15 := .batch 1488 15 (by decide +kernel)
theorem mass6_0_105 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1503 15 := .batch 1503 15 (by decide +kernel)
theorem mass6_0_120 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1518 15 := .batch 1518 15 (by decide +kernel)
theorem mass6_0_135 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1533 15 := .batch 1533 15 (by decide +kernel)
theorem mass6_0_150 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1548 15 := .batch 1548 15 (by decide +kernel)
theorem mass6_0_165 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1563 15 := .batch 1563 15 (by decide +kernel)
theorem mass6_0_180 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1578 15 := .batch 1578 15 (by decide +kernel)
theorem mass6_0_195 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1593 15 := .batch 1593 15 (by decide +kernel)
theorem mass6_0_210 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1608 15 := .batch 1608 15 (by decide +kernel)
theorem mass6_0_225 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1623 15 := .batch 1623 15 (by decide +kernel)
theorem mass6_0 : MassTree weights0 1216 1 rx391 ry391 782 7925179000 1398 240 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass6_0_0 mass6_0_15) (MassTree.append mass6_0_30 mass6_0_45)) (MassTree.append (MassTree.append mass6_0_60 mass6_0_75) (MassTree.append mass6_0_90 mass6_0_105))) (MassTree.append (MassTree.append (MassTree.append mass6_0_120 mass6_0_135) (MassTree.append mass6_0_150 mass6_0_165)) (MassTree.append (MassTree.append mass6_0_180 mass6_0_195) (MassTree.append mass6_0_210 mass6_0_225))))
end Inaba13.Fast
