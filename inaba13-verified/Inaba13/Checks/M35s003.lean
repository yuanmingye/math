import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R976
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass35_3_288 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21506 6 := .batch 21506 6 (by decide +kernel)
theorem mass35_3_294 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21536 6 := .batch 21536 6 (by decide +kernel)
theorem mass35_3_300 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21566 6 := .batch 21566 6 (by decide +kernel)
theorem mass35_3_306 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21596 6 := .batch 21596 6 (by decide +kernel)
theorem mass35_3_312 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21626 6 := .batch 21626 6 (by decide +kernel)
theorem mass35_3_318 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21656 6 := .batch 21656 6 (by decide +kernel)
theorem mass35_3_324 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21686 6 := .batch 21686 6 (by decide +kernel)
theorem mass35_3_330 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21716 6 := .batch 21716 6 (by decide +kernel)
theorem mass35_3_336 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21746 6 := .batch 21746 6 (by decide +kernel)
theorem mass35_3_342 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21776 6 := .batch 21776 6 (by decide +kernel)
theorem mass35_3_348 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21806 6 := .batch 21806 6 (by decide +kernel)
theorem mass35_3_354 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21836 6 := .batch 21836 6 (by decide +kernel)
theorem mass35_3_360 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21866 5 := .batch 21866 5 (by decide +kernel)
theorem mass35_3 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 21506 77 :=
  (MassTree.append (MassTree.append (MassTree.append mass35_3_288 (MassTree.append mass35_3_294 mass35_3_300)) (MassTree.append mass35_3_306 (MassTree.append mass35_3_312 mass35_3_318))) (MassTree.append (MassTree.append mass35_3_324 (MassTree.append mass35_3_330 mass35_3_336)) (MassTree.append (MassTree.append mass35_3_342 mass35_3_348) (MassTree.append mass35_3_354 mass35_3_360))))
end Inaba13.Fast
