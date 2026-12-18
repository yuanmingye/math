import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R108
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass1_0_0 : MassTree weights0 1216 1 rx108 ry108 216 2189052000 243 57 := .batch 243 57 (by decide +kernel)
theorem mass1_0_57 : MassTree weights0 1216 1 rx108 ry108 216 2189052000 300 57 := .batch 300 57 (by decide +kernel)
theorem mass1_0_114 : MassTree weights0 1216 1 rx108 ry108 216 2189052000 357 57 := .batch 357 57 (by decide +kernel)
theorem mass1_0_171 : MassTree weights0 1216 1 rx108 ry108 216 2189052000 414 57 := .batch 414 57 (by decide +kernel)
theorem mass1_0_228 : MassTree weights0 1216 1 rx108 ry108 216 2189052000 471 16 := .batch 471 16 (by decide +kernel)
theorem mass1_0 : MassTree weights0 1216 1 rx108 ry108 216 2189052000 243 244 :=
  (MassTree.append (MassTree.append mass1_0_0 mass1_0_57) (MassTree.append mass1_0_114 (MassTree.append mass1_0_171 mass1_0_228)))
end Inaba13.Fast
