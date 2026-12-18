import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R920
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass27_2_204 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8101 6 := .batch 8101 6 (by decide +kernel)
theorem mass27_2_210 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8119 6 := .batch 8119 6 (by decide +kernel)
theorem mass27_2_216 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8137 6 := .batch 8137 6 (by decide +kernel)
theorem mass27_2_222 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8155 6 := .batch 8155 6 (by decide +kernel)
theorem mass27_2_228 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8173 6 := .batch 8173 6 (by decide +kernel)
theorem mass27_2_234 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8191 6 := .batch 8191 6 (by decide +kernel)
theorem mass27_2_240 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8209 6 := .batch 8209 6 (by decide +kernel)
theorem mass27_2_246 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8227 6 := .batch 8227 6 (by decide +kernel)
theorem mass27_2_252 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8245 6 := .batch 8245 6 (by decide +kernel)
theorem mass27_2_258 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8263 6 := .batch 8263 6 (by decide +kernel)
theorem mass27_2_264 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8281 6 := .batch 8281 6 (by decide +kernel)
theorem mass27_2_270 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8299 6 := .batch 8299 6 (by decide +kernel)
theorem mass27_2_276 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8317 2 := .batch 8317 2 (by decide +kernel)
theorem mass27_2 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8101 74 :=
  (MassTree.append (MassTree.append (MassTree.append mass27_2_204 (MassTree.append mass27_2_210 mass27_2_216)) (MassTree.append mass27_2_222 (MassTree.append mass27_2_228 mass27_2_234))) (MassTree.append (MassTree.append mass27_2_240 (MassTree.append mass27_2_246 mass27_2_252)) (MassTree.append (MassTree.append mass27_2_258 mass27_2_264) (MassTree.append mass27_2_270 mass27_2_276))))
end Inaba13.Fast
