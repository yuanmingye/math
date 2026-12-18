import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1382
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass40_4_272 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30546 4 := .batch 30546 4 (by decide +kernel)
theorem mass40_4_276 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30566 4 := .batch 30566 4 (by decide +kernel)
theorem mass40_4_280 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30586 4 := .batch 30586 4 (by decide +kernel)
theorem mass40_4_284 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30606 4 := .batch 30606 4 (by decide +kernel)
theorem mass40_4_288 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30626 4 := .batch 30626 4 (by decide +kernel)
theorem mass40_4_292 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30646 4 := .batch 30646 4 (by decide +kernel)
theorem mass40_4_296 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30666 4 := .batch 30666 4 (by decide +kernel)
theorem mass40_4_300 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30686 4 := .batch 30686 4 (by decide +kernel)
theorem mass40_4_304 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30706 4 := .batch 30706 4 (by decide +kernel)
theorem mass40_4_308 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30726 4 := .batch 30726 4 (by decide +kernel)
theorem mass40_4_312 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30746 4 := .batch 30746 4 (by decide +kernel)
theorem mass40_4_316 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30766 4 := .batch 30766 4 (by decide +kernel)
theorem mass40_4_320 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30786 4 := .batch 30786 4 (by decide +kernel)
theorem mass40_4_324 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30806 4 := .batch 30806 4 (by decide +kernel)
theorem mass40_4_328 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30826 4 := .batch 30826 4 (by decide +kernel)
theorem mass40_4_332 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30846 4 := .batch 30846 4 (by decide +kernel)
theorem mass40_4_336 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30866 4 := .batch 30866 4 (by decide +kernel)
theorem mass40_4 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30546 68 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass40_4_272 mass40_4_276) (MassTree.append mass40_4_280 mass40_4_284)) (MassTree.append (MassTree.append mass40_4_288 mass40_4_292) (MassTree.append mass40_4_296 mass40_4_300))) (MassTree.append (MassTree.append (MassTree.append mass40_4_304 mass40_4_308) (MassTree.append mass40_4_312 mass40_4_316)) (MassTree.append (MassTree.append mass40_4_320 mass40_4_324) (MassTree.append mass40_4_328 (MassTree.append mass40_4_332 mass40_4_336)))))
end Inaba13.Fast
