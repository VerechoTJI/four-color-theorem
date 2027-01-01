import FourColorTheorem.ColorAlgebra
import FourColorTheorem.Counts
import FourColorTheorem.Calibration
import FourColorTheorem.JointColoring
import FourColorTheorem.Solver

/-!
# Algebraic and arithmetic counts for the same graph

The ATG integer, the width of the coloring pole and the vector space
dimension of the coordinate algebra all count labeled colorings.
The integer equality applies to any finite palette which is a field.
-/

namespace FourColorTheorem
open ColorAlgebra
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem width_eq_dimension (F : Level) (W : Pole →ₗ[ℝ] ℝ)
    (mass : ∀ c : Cell, W c.pole = c.mass) (K : Type) [Field K] [Fintype K] :
    W (coloringPole F G (Fintype.card K)) =
      (Module.finrank K (coordinateRing G K) : ℝ) := by
  rw [sum_coloring F G _ W mass, dimension_eq_partition G K rfl]

theorem dimension_pos_iff :
    0 < Module.finrank Four (fourRing G) ↔ G.Colorable 4 := by
  rw [dimension_four, graph_partition_iff]

theorem Icosahedron.dimension : Module.finrank Four (fourRing graph) = 240 :=
  (dimension_four graph).trans count

theorem Tetrahedron.dimension :
    Module.finrank Four (fourRing (⊤ : SimpleGraph (Fin 4))) = 24 :=
  (dimension_four _).trans count

theorem five_clique_dimension :
    Module.finrank Four (fourRing (⊤ : SimpleGraph (Fin 5))) = 0 :=
  Nat.eq_zero_of_not_pos fun h => five_clique ((dimension_pos_iff _).mp h)

omit [Fintype V] in
/-- Fixing the colors on any clique preserves colorability when its
vertices receive distinct colors. -/
theorem extend_clique {n k : ℕ} (v : Fin k → V)
    (adj : ∀ i j, i ≠ j → G.Adj (v i) (v j)) (t : Fin k ↪ Fin n)
    (colorable : G.Colorable n) :
    ∃ c, Enumeration.Satisfies G (Clique.pins v t) c := by
  obtain ⟨c⟩ := colorable
  obtain ⟨d,hd⟩ := ((Clique.split G v adj t) c).2
  exact ⟨d,hd⟩

theorem triangle_lower_bound (v : Fin 3 → V) (adj : ∀ i j, i ≠ j → G.Adj (v i) (v j))
    (colorable : G.Colorable 4) : 24 ≤ graphPartition G 4 := by
  have pos := (graph_partition_iff G 4).mpr colorable
  rw [Clique.factor G v adj (Fin.castSuccEmb (n := 3))] at pos ⊢
  norm_num [Nat.descFactorial] at pos ⊢
  omega

end FourColorTheorem
