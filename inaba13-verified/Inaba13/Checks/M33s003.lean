import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R813
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass33_3_336 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 18098 7 := .batch 18098 7 (by decide +kernel)
theorem mass33_3_343 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 18133 7 := .batch 18133 7 (by decide +kernel)
theorem mass33_3_350 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 18168 7 := .batch 18168 7 (by decide +kernel)
theorem mass33_3_357 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 18203 7 := .batch 18203 7 (by decide +kernel)
theorem mass33_3_364 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 18238 1 := .batch 18238 1 (by decide +kernel)
theorem mass33_3 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 18098 29 :=
  (MassTree.append (MassTree.append mass33_3_336 mass33_3_343) (MassTree.append mass33_3_350 (MassTree.append mass33_3_357 mass33_3_364)))
end Inaba13.Fast
