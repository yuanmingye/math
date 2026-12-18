import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R54
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass0_0_0 : MassTree weights0 1216 1 rx54 ry54 108 1094526000 76 115 := .batch 76 115 (by decide +kernel)
theorem mass0_0_115 : MassTree weights0 1216 1 rx54 ry54 108 1094526000 191 53 := .batch 191 53 (by decide +kernel)
theorem mass0_0 : MassTree weights0 1216 1 rx54 ry54 108 1094526000 76 168 :=
  (MassTree.append mass0_0_0 mass0_0_115)
end Inaba13.Fast
