import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R552
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass23_0_0 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4577 11 := .batch 4577 11 (by decide +kernel)
theorem mass23_0_11 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4610 11 := .batch 4610 11 (by decide +kernel)
theorem mass23_0_22 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4643 11 := .batch 4643 11 (by decide +kernel)
theorem mass23_0_33 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4676 11 := .batch 4676 11 (by decide +kernel)
theorem mass23_0_44 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4709 11 := .batch 4709 11 (by decide +kernel)
theorem mass23_0_55 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4742 11 := .batch 4742 11 (by decide +kernel)
theorem mass23_0_66 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4775 11 := .batch 4775 11 (by decide +kernel)
theorem mass23_0_77 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4808 11 := .batch 4808 11 (by decide +kernel)
theorem mass23_0_88 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4841 11 := .batch 4841 11 (by decide +kernel)
theorem mass23_0_99 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4874 11 := .batch 4874 11 (by decide +kernel)
theorem mass23_0_110 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4907 11 := .batch 4907 11 (by decide +kernel)
theorem mass23_0_121 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4940 11 := .batch 4940 11 (by decide +kernel)
theorem mass23_0_132 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4973 7 := .batch 4973 7 (by decide +kernel)
theorem mass23_0 : MassTree weights3 832 3 rx552 ry552 1104 11231764800 4577 139 :=
  (MassTree.append (MassTree.append (MassTree.append mass23_0_0 (MassTree.append mass23_0_11 mass23_0_22)) (MassTree.append mass23_0_33 (MassTree.append mass23_0_44 mass23_0_55))) (MassTree.append (MassTree.append mass23_0_66 (MassTree.append mass23_0_77 mass23_0_88)) (MassTree.append (MassTree.append mass23_0_99 mass23_0_110) (MassTree.append mass23_0_121 mass23_0_132))))
end Inaba13.Fast
