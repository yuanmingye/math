import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1382
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass40_2_136 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29866 4 := .batch 29866 4 (by decide +kernel)
theorem mass40_2_140 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29886 4 := .batch 29886 4 (by decide +kernel)
theorem mass40_2_144 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29906 4 := .batch 29906 4 (by decide +kernel)
theorem mass40_2_148 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29926 4 := .batch 29926 4 (by decide +kernel)
theorem mass40_2_152 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29946 4 := .batch 29946 4 (by decide +kernel)
theorem mass40_2_156 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29966 4 := .batch 29966 4 (by decide +kernel)
theorem mass40_2_160 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29986 4 := .batch 29986 4 (by decide +kernel)
theorem mass40_2_164 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30006 4 := .batch 30006 4 (by decide +kernel)
theorem mass40_2_168 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30026 4 := .batch 30026 4 (by decide +kernel)
theorem mass40_2_172 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30046 4 := .batch 30046 4 (by decide +kernel)
theorem mass40_2_176 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30066 4 := .batch 30066 4 (by decide +kernel)
theorem mass40_2_180 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30086 4 := .batch 30086 4 (by decide +kernel)
theorem mass40_2_184 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30106 4 := .batch 30106 4 (by decide +kernel)
theorem mass40_2_188 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30126 4 := .batch 30126 4 (by decide +kernel)
theorem mass40_2_192 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30146 4 := .batch 30146 4 (by decide +kernel)
theorem mass40_2_196 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30166 4 := .batch 30166 4 (by decide +kernel)
theorem mass40_2_200 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 30186 4 := .batch 30186 4 (by decide +kernel)
theorem mass40_2 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29866 68 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass40_2_136 mass40_2_140) (MassTree.append mass40_2_144 mass40_2_148)) (MassTree.append (MassTree.append mass40_2_152 mass40_2_156) (MassTree.append mass40_2_160 mass40_2_164))) (MassTree.append (MassTree.append (MassTree.append mass40_2_168 mass40_2_172) (MassTree.append mass40_2_176 mass40_2_180)) (MassTree.append (MassTree.append mass40_2_184 mass40_2_188) (MassTree.append mass40_2_192 (MassTree.append mass40_2_196 mass40_2_200)))))
end Inaba13.Fast
