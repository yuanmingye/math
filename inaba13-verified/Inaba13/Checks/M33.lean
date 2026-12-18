import Inaba13.Checks.M33s000
import Inaba13.Checks.M33s001
import Inaba13.Checks.M33s002
import Inaba13.Checks.M33s003
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums33 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 16418 365 :=
  (MassTree.append (MassTree.append mass33_0 mass33_1) (MassTree.append mass33_2 mass33_3))
end Inaba13.Fast
