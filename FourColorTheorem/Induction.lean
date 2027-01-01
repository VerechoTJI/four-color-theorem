import FourColorTheorem.Exclusion
import FourColorTheorem.ArithmeticWidth
import FourColorTheorem.LocalCounts
import FourColorTheorem.PlaneTransfer
import FourColorTheorem.Compactness
import FourColor.Finitize

/-!
# From the local certificates to a positive face tensor

The induction invariant is a time with positive weight in the edge
table. A coloring supplies such a time. In the reverse direction, strict
monotonicity and ATG factorization recover a positive integer count.
A different pole keeps track of the transfers between faces. Its width
rules out a minimal counterexample, using the inputs from Certificates.
-/

namespace FourColorTheorem
open FourColor FourColorStudy
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

universe u

variable {D : Type} [Fintype D]

/-- The seven exclusions give k = 12 and therefore the contradiction 24 ≤ 0. -/
theorem no_minimal (checks : LocalChecks) (F : Level) (G : Hypermap D) : ¬ G.MinimalCounterExample :=
  impossible_at_twelve F sacWidth sacWidth_cell sacWidth_mono checks G

/-- The positive time is taken at a common level for all smaller maps.
It is allowed to depend on the map. -/
theorem edge_time_of_checks (checks : LocalChecks) (F : Level) (G : Hypermap D)
    (geo : G.PlanarBridgelessPlainPrecubic) :
    ∃ z : Time, 0 < (edgePole G F).val (.inr z) := by
  suffices ∀ n : ℕ, ∀ (X : Type) [Fintype X] (H : Hypermap X),
      H.PlanarBridgelessPlainPrecubic → Fintype.card X = n →
      ∃ z : Time, 0 < (edgePole H F).val (.inr z) from
    this _ D G geo rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X inst H shape card
    by_contra dark
    apply no_minimal checks F H
    refine ⟨shape, (fun k => dark (time_of_coloring H F k)), ?_⟩
    intro Y _ K smaller lt
    have visible := ih _ (lt.trans_eq card) Y K smaller rfl
    exact (partition_iff K).mp
      ((edge_time_iff K F sacWidth sacWidth_cell sacWidth_strict).mp visible)

/-- Integrating the time table gives the positive ATG contraction. -/
theorem positive_partition_of_checks (checks : LocalChecks) (G : Hypermap D)
    (geo : G.PlanarBridgelessPlainPrecubic) : 0 < Z G :=
  (edge_time_iff G TimeBands.level sacWidth sacWidth_cell sacWidth_strict).mp
    (edge_time_of_checks checks TimeBands.level G geo)

theorem finite_graph_of_checks (checks : LocalChecks) : GraphFourColorStatement.{u} := by
  intro V finite G drawing
  obtain ⟨X, inst, H, shape, back⟩ := reduce_drawing drawing
  exact (colorable_four_iff G).mp
    (back ((partition_iff H).mp (positive_partition_of_checks checks H shape)))

theorem hypermap_of_checks (checks : LocalChecks) (G : Hypermap D)
    (geo : G.PlanarBridgeless) : G.FourColorable := by
  classical
  apply G.cube_colorable
  apply (partition_iff G.cube).mp
  exact positive_partition_of_checks checks G.cube {
    planar := G.planar_cube.mpr geo.planar
    bridgeless := G.bridgeless_cube.mpr geo.bridgeless
    plain := G.plain_cube
    precubic := G.cube.cubic_precubic G.cubic_cube }

open FourColor.RealPlane in
theorem map_of_checks (checks : LocalChecks) (m : Map) (hm : SimpleMap m) :
    ColorableWith 4 m := by
  refine compactness_extension ?_ m hm
  intro m' h
  obtain ⟨X, inst, dec, G, geo, back⟩ := discretize_to_hypermap h
  exact back (hypermap_of_checks checks G geo)

end FourColorTheorem
