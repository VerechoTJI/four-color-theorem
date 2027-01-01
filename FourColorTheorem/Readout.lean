import FourColorTheorem.ChargeEstimate
import FourColorTheorem.Slots

/-!
# Recovering individual balances from a pole

The normalized width controls a global sum. Evaluating the pole at
specific times recovers every individual score, including negative
scores and those on the last interval of the enumeration.
-/

namespace FourColorTheorem
open FourColor TimeBands
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open scoped Classical
noncomputable section

variable (F : Level) {D : Type} [Fintype D] (G : Hypermap D)

/-- The pole obtained by transferring charges has exactly the same
representation as a finite table of final balances. -/
theorem profile_as_table :
    profile F G = encode F (fun s => (credit G s : ℝ)) := by
  rw [profile, ledger_by_node F _ _ _ _ _ (fun _ => Finset.mem_univ _)]
  rfl

/-- Only the term for the queried face contributes. -/
theorem read_credit (s : Face G) :
    sheet (profile F G) (location F G s) = (credit G s : ℝ) := by
  rw [profile_as_table]
  exact sample F _ s

theorem read_score (d : D) :
    sheet (profile F G) (location F G (owner G d)) = (G.dscore d : ℝ) := by
  rw [read_credit, credit, balance_eq]

theorem read_positive (s : Face G) :
    0 < sheet (profile F G) (location F G s) ↔ s ∈ positiveFaces G := by
  simp [read_credit, positiveFaces]

end
end FourColorTheorem
