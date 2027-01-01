import FourColorTheorem.ChargeEstimate
import FourColor.ChargeBound

/-!
# Quantitative exclusion of small arities

In a minimal counterexample every face has arity at least five.
Excluding positive faces of arities 5 through k - 1 therefore makes k
a lower bound for the arity of every positive face. The width estimate
then requires N (12 - k) ≥ 24 for their number N (natural subtraction).
-/

namespace FourColorTheorem
open FourColor
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

/-- The two types of finite checks used in the induction. -/
structure LocalChecks : Prop where
  reducible : Reducibility
  excluded : ∀ n : ℕ, 5 ≤ n → n < 12 → ExcludedArity.{0} n

variable {D : Type} [Fintype D] {G : Hypermap D}
  (F : Level) (W : Pole →ₗ[ℝ] ℝ) (cell : ∀ c : Cell, W c.pole = c.mass) (mono : Monotone W)

include F W cell mono

/-- The number of positive faces required by an initial segment of the checks. -/
theorem after_exclusions (red : Reducibility) (k : ℕ)
    (excluded : ∀ n, 5 ≤ n → n < k → ExcludedArity.{0} n)
    (minimal : G.MinimalCounterExample) :
    24 ≤ (positiveFaces G).card * (12 - k) := by
  classical
  have lower := Hypermap.minimal_counter_example_is_plain_cubic_pentagonal minimal
  apply remaining_faces G F W cell mono minimal.toPlanarPlainCubicConnected
    (dscore1_le_five red minimal) k
  intro d pos
  by_contra! lt
  exact excluded _ (lower.pentagonal d) lt red G d ⟨minimal, pos⟩ rfl

/-- Before checking arity eleven, a counterexample needs at least 24
distinct positive faces. Every one of them must have arity eleven. -/
theorem last_arity (red : Reducibility)
    (excluded : ∀ n, 5 ≤ n → n < 11 → ExcludedArity.{0} n)
    (minimal : G.MinimalCounterExample) :
    24 ≤ (positiveFaces G).card ∧ ∀ d, 0 < G.dscore d → G.arity d = 11 := by
  refine ⟨by simpa using after_exclusions F W cell mono red 11 excluded minimal, ?_⟩
  intro d pos
  have cap := credit_bound G (dscore1_le_five red minimal) d
  rw [credit, balance_eq] at cap
  classical
  have lower := Hypermap.minimal_counter_example_is_plain_cubic_pentagonal minimal
  have hn := lower.pentagonal d
  by_contra ne
  exact excluded _ hn (by omega) red G d ⟨minimal, pos⟩ rfl

theorem impossible_at_twelve (checks : LocalChecks) (G : Hypermap D) :
    ¬ G.MinimalCounterExample := by
  intro minimal
  have bad := after_exclusions F W cell mono checks.reducible 12 checks.excluded minimal
  norm_num at bad

end FourColorTheorem
