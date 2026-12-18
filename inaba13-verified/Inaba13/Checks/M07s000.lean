import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R415
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass7_0_0 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1763 15 := .batch 1763 15 (by decide +kernel)
theorem mass7_0_15 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1778 15 := .batch 1778 15 (by decide +kernel)
theorem mass7_0_30 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1793 15 := .batch 1793 15 (by decide +kernel)
theorem mass7_0_45 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1808 15 := .batch 1808 15 (by decide +kernel)
theorem mass7_0_60 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1823 15 := .batch 1823 15 (by decide +kernel)
theorem mass7_0_75 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1838 15 := .batch 1838 15 (by decide +kernel)
theorem mass7_0_90 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1853 15 := .batch 1853 15 (by decide +kernel)
theorem mass7_0_105 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1868 5 := .batch 1868 5 (by decide +kernel)
theorem mass7_0 : MassTree weights0 1216 1 rx415 ry415 830 8411635000 1763 110 :=
  (MassTree.append (MassTree.append (MassTree.append mass7_0_0 mass7_0_15) (MassTree.append mass7_0_30 mass7_0_45)) (MassTree.append (MassTree.append mass7_0_60 mass7_0_75) (MassTree.append mass7_0_90 mass7_0_105)))
end Inaba13.Fast
