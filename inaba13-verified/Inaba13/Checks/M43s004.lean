import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1626
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass43_4_228 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35798 3 := .batch 35798 3 (by decide +kernel)
theorem mass43_4_231 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35813 3 := .batch 35813 3 (by decide +kernel)
theorem mass43_4_234 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35828 3 := .batch 35828 3 (by decide +kernel)
theorem mass43_4_237 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35843 3 := .batch 35843 3 (by decide +kernel)
theorem mass43_4_240 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35858 3 := .batch 35858 3 (by decide +kernel)
theorem mass43_4_243 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35873 3 := .batch 35873 3 (by decide +kernel)
theorem mass43_4_246 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35888 3 := .batch 35888 3 (by decide +kernel)
theorem mass43_4_249 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35903 3 := .batch 35903 3 (by decide +kernel)
theorem mass43_4_252 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35918 3 := .batch 35918 3 (by decide +kernel)
theorem mass43_4_255 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35933 3 := .batch 35933 3 (by decide +kernel)
theorem mass43_4_258 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35948 3 := .batch 35948 3 (by decide +kernel)
theorem mass43_4_261 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35963 3 := .batch 35963 3 (by decide +kernel)
theorem mass43_4_264 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35978 3 := .batch 35978 3 (by decide +kernel)
theorem mass43_4_267 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35993 3 := .batch 35993 3 (by decide +kernel)
theorem mass43_4_270 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36008 3 := .batch 36008 3 (by decide +kernel)
theorem mass43_4_273 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36023 3 := .batch 36023 3 (by decide +kernel)
theorem mass43_4_276 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36038 3 := .batch 36038 3 (by decide +kernel)
theorem mass43_4_279 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36053 3 := .batch 36053 3 (by decide +kernel)
theorem mass43_4_282 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 36068 3 := .batch 36068 3 (by decide +kernel)
theorem mass43_4 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35798 57 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass43_4_228 mass43_4_231) (MassTree.append mass43_4_234 mass43_4_237)) (MassTree.append (MassTree.append mass43_4_240 mass43_4_243) (MassTree.append mass43_4_246 (MassTree.append mass43_4_249 mass43_4_252)))) (MassTree.append (MassTree.append (MassTree.append mass43_4_255 mass43_4_258) (MassTree.append mass43_4_261 (MassTree.append mass43_4_264 mass43_4_267))) (MassTree.append (MassTree.append mass43_4_270 mass43_4_273) (MassTree.append mass43_4_276 (MassTree.append mass43_4_279 mass43_4_282)))))
end Inaba13.Fast
