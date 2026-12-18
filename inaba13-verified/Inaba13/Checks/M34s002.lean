import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R894
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass34_2_204 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19262 6 := .batch 19262 6 (by decide +kernel)
theorem mass34_2_210 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19292 6 := .batch 19292 6 (by decide +kernel)
theorem mass34_2_216 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19322 6 := .batch 19322 6 (by decide +kernel)
theorem mass34_2_222 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19352 6 := .batch 19352 6 (by decide +kernel)
theorem mass34_2_228 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19382 6 := .batch 19382 6 (by decide +kernel)
theorem mass34_2_234 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19412 6 := .batch 19412 6 (by decide +kernel)
theorem mass34_2_240 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19442 6 := .batch 19442 6 (by decide +kernel)
theorem mass34_2_246 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19472 6 := .batch 19472 6 (by decide +kernel)
theorem mass34_2_252 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19502 6 := .batch 19502 6 (by decide +kernel)
theorem mass34_2_258 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19532 6 := .batch 19532 6 (by decide +kernel)
theorem mass34_2_264 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19562 6 := .batch 19562 6 (by decide +kernel)
theorem mass34_2_270 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19592 6 := .batch 19592 6 (by decide +kernel)
theorem mass34_2_276 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19622 6 := .batch 19622 6 (by decide +kernel)
theorem mass34_2_282 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19652 6 := .batch 19652 6 (by decide +kernel)
theorem mass34_2_288 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19682 6 := .batch 19682 6 (by decide +kernel)
theorem mass34_2_294 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19712 6 := .batch 19712 6 (by decide +kernel)
theorem mass34_2_300 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19742 6 := .batch 19742 6 (by decide +kernel)
theorem mass34_2 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19262 102 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass34_2_204 mass34_2_210) (MassTree.append mass34_2_216 mass34_2_222)) (MassTree.append (MassTree.append mass34_2_228 mass34_2_234) (MassTree.append mass34_2_240 mass34_2_246))) (MassTree.append (MassTree.append (MassTree.append mass34_2_252 mass34_2_258) (MassTree.append mass34_2_264 mass34_2_270)) (MassTree.append (MassTree.append mass34_2_276 mass34_2_282) (MassTree.append mass34_2_288 (MassTree.append mass34_2_294 mass34_2_300)))))
end Inaba13.Fast
