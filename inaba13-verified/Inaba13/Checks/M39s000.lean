import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1301
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass39_0_0 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27362 4 := .batch 27362 4 (by decide +kernel)
theorem mass39_0_4 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27382 4 := .batch 27382 4 (by decide +kernel)
theorem mass39_0_8 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27402 4 := .batch 27402 4 (by decide +kernel)
theorem mass39_0_12 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27422 4 := .batch 27422 4 (by decide +kernel)
theorem mass39_0_16 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27442 4 := .batch 27442 4 (by decide +kernel)
theorem mass39_0_20 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27462 4 := .batch 27462 4 (by decide +kernel)
theorem mass39_0_24 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27482 4 := .batch 27482 4 (by decide +kernel)
theorem mass39_0_28 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27502 4 := .batch 27502 4 (by decide +kernel)
theorem mass39_0_32 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27522 4 := .batch 27522 4 (by decide +kernel)
theorem mass39_0_36 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27542 4 := .batch 27542 4 (by decide +kernel)
theorem mass39_0_40 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27562 4 := .batch 27562 4 (by decide +kernel)
theorem mass39_0_44 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27582 4 := .batch 27582 4 (by decide +kernel)
theorem mass39_0_48 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27602 4 := .batch 27602 4 (by decide +kernel)
theorem mass39_0_52 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27622 4 := .batch 27622 4 (by decide +kernel)
theorem mass39_0_56 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27642 4 := .batch 27642 4 (by decide +kernel)
theorem mass39_0_60 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27662 4 := .batch 27662 4 (by decide +kernel)
theorem mass39_0_64 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27682 4 := .batch 27682 4 (by decide +kernel)
theorem mass39_0_68 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27702 4 := .batch 27702 4 (by decide +kernel)
theorem mass39_0 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27362 72 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass39_0_0 mass39_0_4) (MassTree.append mass39_0_8 mass39_0_12)) (MassTree.append (MassTree.append mass39_0_16 mass39_0_20) (MassTree.append mass39_0_24 (MassTree.append mass39_0_28 mass39_0_32)))) (MassTree.append (MassTree.append (MassTree.append mass39_0_36 mass39_0_40) (MassTree.append mass39_0_44 mass39_0_48)) (MassTree.append (MassTree.append mass39_0_52 mass39_0_56) (MassTree.append mass39_0_60 (MassTree.append mass39_0_64 mass39_0_68)))))
end Inaba13.Fast
