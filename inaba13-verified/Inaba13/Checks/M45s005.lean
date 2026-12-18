import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1788
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass45_5_255 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39581 3 := .batch 39581 3 (by decide +kernel)
theorem mass45_5_258 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39596 3 := .batch 39596 3 (by decide +kernel)
theorem mass45_5_261 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39611 3 := .batch 39611 3 (by decide +kernel)
theorem mass45_5_264 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39626 3 := .batch 39626 3 (by decide +kernel)
theorem mass45_5_267 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39641 3 := .batch 39641 3 (by decide +kernel)
theorem mass45_5_270 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39656 3 := .batch 39656 3 (by decide +kernel)
theorem mass45_5_273 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39671 3 := .batch 39671 3 (by decide +kernel)
theorem mass45_5_276 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39686 3 := .batch 39686 3 (by decide +kernel)
theorem mass45_5_279 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39701 3 := .batch 39701 3 (by decide +kernel)
theorem mass45_5_282 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39716 3 := .batch 39716 3 (by decide +kernel)
theorem mass45_5_285 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39731 3 := .batch 39731 3 (by decide +kernel)
theorem mass45_5_288 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39746 3 := .batch 39746 3 (by decide +kernel)
theorem mass45_5_291 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39761 3 := .batch 39761 3 (by decide +kernel)
theorem mass45_5_294 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39776 3 := .batch 39776 3 (by decide +kernel)
theorem mass45_5_297 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39791 3 := .batch 39791 3 (by decide +kernel)
theorem mass45_5_300 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39806 3 := .batch 39806 3 (by decide +kernel)
theorem mass45_5_303 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39821 3 := .batch 39821 3 (by decide +kernel)
theorem mass45_5 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39581 51 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass45_5_255 mass45_5_258) (MassTree.append mass45_5_261 mass45_5_264)) (MassTree.append (MassTree.append mass45_5_267 mass45_5_270) (MassTree.append mass45_5_273 mass45_5_276))) (MassTree.append (MassTree.append (MassTree.append mass45_5_279 mass45_5_282) (MassTree.append mass45_5_285 mass45_5_288)) (MassTree.append (MassTree.append mass45_5_291 mass45_5_294) (MassTree.append mass45_5_297 (MassTree.append mass45_5_300 mass45_5_303)))))
end Inaba13.Fast
