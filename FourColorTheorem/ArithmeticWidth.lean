import FourColorTheorem.ChargeEstimate
import FourColorTheorem.WidthUniqueness
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pole

/-!
# Using the SAC width on the entire space of poles

This is the width component of SAC.Weights, expressed by exactly the
composition used for that field in OAI's BSDSpec/SAC/Weights.lean.
We only need the pole dictionary and P2's width theorem. No choice
of a hypothetical system of weights is required.
-/

namespace FourColorTheorem
open OAI.NumberTheory.BirchSwinnertonDyer
open BSDSpec.SAC
open FourColor
noncomputable section

/-- Pull back the P2 integral to the SAC pole space. -/
def sacWidth : Pole →ₗ[ℝ] ℝ := BSD.P2.Pole.widthLinear.comp poles

theorem sacWidth_cell (c : Cell) : sacWidth c.pole = c.mass := by
  change (poles c.pole).width = c.mass
  rw [poles_cell, BSD.P2.Cell.width_pole, mass_cells]

theorem sacWidth_H : sacWidth H = 1 := by
  change (poles H).width = 1
  rw [poles_H, BSD.P2.Pole.width_H]

theorem weights_eq_sacWidth (W : Weights) : W.width = sacWidth :=
  width_unique W sacWidth sacWidth_cell sacWidth_H

theorem sacWidth_strict : StrictMono sacWidth := by
  intro p q h
  change (poles p).width < (poles q).width
  apply BSD.P2.Pole.strictMono_width
  exact lt_of_le_not_ge ((poles_le p q).mpr h.le) fun rev => h.not_ge ((poles_le q p).mp rev)

theorem sacWidth_mono : Monotone sacWidth := sacWidth_strict.monotone

variable (F : Level) {D : Type} [Fintype D] (G : Hypermap D)

/-- The full integral on the arithmetic space has value 120 as well. -/
theorem total_sac_width (hG : G.PlanarPlainCubicConnected) :
    sacWidth (profile F G) = 120 :=
  (profile_width_eq G F sacWidth sacWidth_cell).trans (total_width F G hG)

include F in
/-- A quantitative version of the positive-face step. -/
theorem four_positive_faces (hG : G.PlanarPlainCubicConnected)
    (minDeg : ∀ d, 5 ≤ G.arity d) (cap : ∀ d, G.dscore1 d ≤ 5) :
    4 ≤ (positiveFaces G).card :=
  four_positive_of_width G F sacWidth sacWidth_cell sacWidth_mono hG minDeg cap

include F in
/-- At least one of these faces has a representative dart, even though
the type of the argument need not have a global inhabitant. -/
theorem positive_bounded_face (hG : G.PlanarPlainCubicConnected)
    (minDeg : ∀ d, 5 ≤ G.arity d) (cap : ∀ d, G.dscore1 d ≤ 5) :
    ∃ d, 0 < G.dscore d ∧ 5 ≤ G.arity d ∧ G.arity d < 12 := by
  have many := four_positive_faces F G hG minDeg cap
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (positiveFaces G).card by omega)
  obtain ⟨d,rfl⟩ := owner_surj G s
  have good := (Finset.mem_filter.mp hs).2
  have capd := credit_bound G cap d
  refine ⟨d, ?_, minDeg d, ?_⟩
  · rw [← balance_eq]
    exact good
  · have : 0 < credit G (owner G d) := good
    omega

end
end FourColorTheorem
