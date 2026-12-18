import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R828
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass26_0_0 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6657 7 := .batch 6657 7 (by decide +kernel)
theorem mass26_0_7 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6678 7 := .batch 6678 7 (by decide +kernel)
theorem mass26_0_14 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6699 7 := .batch 6699 7 (by decide +kernel)
theorem mass26_0_21 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6720 7 := .batch 6720 7 (by decide +kernel)
theorem mass26_0_28 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6741 7 := .batch 6741 7 (by decide +kernel)
theorem mass26_0_35 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6762 7 := .batch 6762 7 (by decide +kernel)
theorem mass26_0_42 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6783 7 := .batch 6783 7 (by decide +kernel)
theorem mass26_0_49 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6804 7 := .batch 6804 7 (by decide +kernel)
theorem mass26_0_56 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6825 7 := .batch 6825 7 (by decide +kernel)
theorem mass26_0_63 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6846 7 := .batch 6846 7 (by decide +kernel)
theorem mass26_0_70 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6867 7 := .batch 6867 7 (by decide +kernel)
theorem mass26_0_77 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6888 7 := .batch 6888 7 (by decide +kernel)
theorem mass26_0_84 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6909 7 := .batch 6909 7 (by decide +kernel)
theorem mass26_0_91 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6930 7 := .batch 6930 7 (by decide +kernel)
theorem mass26_0_98 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6951 7 := .batch 6951 7 (by decide +kernel)
theorem mass26_0_105 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6972 7 := .batch 6972 7 (by decide +kernel)
theorem mass26_0 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6657 112 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass26_0_0 mass26_0_7) (MassTree.append mass26_0_14 mass26_0_21)) (MassTree.append (MassTree.append mass26_0_28 mass26_0_35) (MassTree.append mass26_0_42 mass26_0_49))) (MassTree.append (MassTree.append (MassTree.append mass26_0_56 mass26_0_63) (MassTree.append mass26_0_70 mass26_0_77)) (MassTree.append (MassTree.append mass26_0_84 mass26_0_91) (MassTree.append mass26_0_98 mass26_0_105))))
end Inaba13.Fast
