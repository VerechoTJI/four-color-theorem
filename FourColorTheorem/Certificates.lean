import FourColorTheorem.Induction
import FourColor.Reducibility
import FourColor.Present.P5.Exclude
import FourColor.Present.P6.Exclude
import FourColor.Present.P7.Exclude
import FourColor.Present.P8.Exclude
import FourColor.Present.P9.Exclude
import FourColor.Present.P10.Exclude
import FourColor.Present.P11.Exclude

/-!
# The finite inputs

The configuration proofs and the seven case trees come from the Lean
port of Gonthier's proof. See vendor/fourcolor-study/upstream/NOTICE.
The input type records exactly the statements used by our induction.
-/

namespace FourColorTheorem
open FourColor

theorem localChecks : LocalChecks := by
  constructor
  · unfold Reducibility
    rw [length_theConfigs]
    exact theReducibility
  · intro n lo hi
    have cases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exclude5
    · exact exclude6
    · exact exclude7
    · exact exclude8
    · exact exclude9
    · exact exclude10
    · exact exclude11

end FourColorTheorem
