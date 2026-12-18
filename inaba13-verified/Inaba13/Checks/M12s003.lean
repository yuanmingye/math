import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R781
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass12_3_360 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3521 6 := .batch 3521 6 (by decide +kernel)
theorem mass12_3 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3521 6 :=
  mass12_3_360
end Inaba13.Fast
