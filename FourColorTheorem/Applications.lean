import FourColorTheorem.Theorem
import FourColorTheorem.CliqueSum
import FourColorTheorem.Identities
import FourColorTheorem.Readout

/-!
# Consequences and regression checks

These corollaries use the theorem with no local assumptions left over.
They connect it to the counting tensor and to the original question
about changing two colors after removing a vertex.
-/

namespace FourColorTheorem
open FourColorStudy ColorAlgebra
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

/-- The same integer counts legal face colorings and measures the width
of all locally accepted endpoint assignments, at every level. -/
theorem edge_width_count {D : Type} [Fintype D] (F : Level) (G : FourColor.Hypermap D) :
    sacWidth (edgePole G F) = (Nat.card {k // G.Coloring k} : ℝ) :=
  (edgePole_width G F sacWidth sacWidth_cell).trans (congrArg Nat.cast (count_colorings G))

theorem edge_width_pos {D : Type} [Fintype D] (F : Level) (G : FourColor.Hypermap D)
    (shape : G.PlanarBridgeless) : 0 < sacWidth (edgePole G F) := by
  rw [edgePole_width G F sacWidth sacWidth_cell, Nat.cast_pos]
  exact positive_partition G shape

/-- The graph tensor itself has nonempty support. -/
theorem plane_partition {V : Type} [Fintype V] (G : SimpleGraph V)
    (drawing : IsPlaneEmbeddable G) : 0 < graphPartition G 4 :=
  (graph_partition_iff G 4).mpr (four_color_theorem G drawing)

/-- The official width of the pole counts labelings by a palette of size n. -/
theorem sac_count {V : Type} [Fintype V] (F : Level) (G : SimpleGraph V) (n : ℕ) :
    sacWidth (coloringPole F G n) = (Nat.card (G.Coloring (Fin n)) : ℝ) := by
  rw [sum_coloring F G n sacWidth sacWidth_cell, graph_partition_count]

theorem sac_dimension {V : Type} [Fintype V] (F : Level) (G : SimpleGraph V) :
    sacWidth (coloringPole F G 4) = (Module.finrank Four (fourRing G) : ℝ) := by
  rw [sum_coloring F G 4 sacWidth sacWidth_cell, dimension_four]

theorem plane_width_pos {V : Type} [Fintype V] (G : SimpleGraph V)
    (drawing : IsPlaneEmbeddable G) (F : Level) : 0 < sacWidth (coloringPole F G 4) := by
  rw [sum_coloring F G 4 sacWidth sacWidth_cell]
  exact_mod_cast plane_partition G drawing

/-- The same positive count is recovered from the boundary alone. -/
theorem plane_boundary_width {V A B I : Type} [Fintype V] [Fintype I]
    {G : SimpleGraph V} (s : Separation G A B I) (drawing : IsPlaneEmbeddable G)
    (F : Level) : 0 < sacWidth (s.coupled F 4) := by
  rw [s.read_width F (0 : Fin 4) sacWidth sacWidth_cell]
  exact_mod_cast plane_partition G drawing

/-- The finite-field formulation also covers drawings with infinitely many vertices. -/
theorem plane_equations {V : Type} (G : SimpleGraph V) (drawing : IsPlaneEmbeddable G) :
    ∃ c : V → Four, ∀ x y, G.Adj x y → (c x - c y) ^ 3 = 1 :=
  (equations_iff G).mpr (four_color_any G drawing)

theorem plane_dimension {V : Type} [Fintype V] (G : SimpleGraph V)
    (drawing : IsPlaneEmbeddable G) : 0 < Module.finrank Four (fourRing G) :=
  (dimension_pos_iff G).mpr (four_color_theorem G drawing)

theorem plane_triangle {V : Type} [Fintype V] (G : SimpleGraph V)
    (drawing : IsPlaneEmbeddable G) (v : Fin 3 → V)
    (adj : ∀ i j, i ≠ j → G.Adj (v i) (v j)) : 24 ≤ graphPartition G 4 :=
  triangle_lower_bound G v adj (four_color_theorem G drawing)

/-- The input drawing is used in the proof of success. The executable
search itself reads just the adjacency test and the vertex list. -/
def paint {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (drawing : IsPlaneEmbeddable G) (xs : List V) (distinct : xs.Nodup) (cover : ∀ x, x ∈ xs) :
    G.Coloring (Fin 4) :=
  Enumeration.four G xs distinct cover (four_color_theorem G drawing)

/-- A fixed, injective precoloring of a clique can also be requested. -/
def paint_extending {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (drawing : IsPlaneEmbeddable G) (xs : List V) (distinct : xs.Nodup) (cover : ∀ x, x ∈ xs)
    {k : ℕ} (v : Fin k → V) (adj : ∀ i j, i ≠ j → G.Adj (v i) (v j))
    (t : Fin k ↪ Fin 4) : Clique.Extensions G v t :=
  Enumeration.witness G (Clique.pins v t) 0 xs distinct cover
    (extend_clique G v adj t (four_color_theorem G drawing))

/-- One coloring works for both sets of constraints when their union
has a drawing. On the time axis they must agree on at least one cell. -/
theorem plane_common_time {V : Type} [Fintype V] (G H : SimpleGraph V)
    (drawing : IsPlaneEmbeddable (G ⊔ H)) (F : Level) :
    ∃ z : Time, (coloringPole F G 4).val (.inr z) * (coloringPole F H 4).val (.inr z) ≠ 0 :=
  (overlap_iff F G H 4).mp (four_color_theorem _ drawing)

/-- A favorable deletion coloring exists for every vertex. The coloring
may depend on the vertex. -/
theorem plane_signal {V : Type} (G : SimpleGraph V) (drawing : IsPlaneEmbeddable G)
    (v : V) (F : Level) :
    ∃ c, ProperOn G {v}ᶜ c ∧ ¬ Pin (signal F fun p => ¬ Blocked G {v}ᶜ v c p.1 p.2) :=
  (colorable_iff_signal G v F).mp (four_color_any G drawing)

/-- Four colors are sometimes necessary, as witnessed by a plane drawing. -/
theorem sharp : ∃ G : SimpleGraph (Fin 4),
    IsPlaneEmbeddable G ∧ G.Colorable 4 ∧ ¬ G.Colorable 3 :=
  ⟨⊤, Tetrahedron.planar, four_color_theorem _ Tetrahedron.planar, Tetrahedron.needs_four⟩

/-- The graph hypothesis excludes the five-clique. -/
theorem five_not_plane : ¬ IsPlaneEmbeddable (⊤ : SimpleGraph (Fin 5)) :=
  fun d => five_clique (four_color_theorem _ d)

/-- A plane graph outside the scope of the three original local tests.
This proof uses the drawing and never reads the explicit color table. -/
theorem Icosahedron.from_drawing :
    graph.Colorable 4 ∧ ∀ v, ¬ Configuration graph {v}ᶜ v :=
  ⟨four_color_theorem _ planar, uncovered⟩

/-- A stuck deletion coloring can coexist with a favorable one, even
for an actual drawing of the same graph. -/
theorem Example.planar_switch (F : Level) :
    IsPlaneEmbeddable graph ∧
    Pin (signal F fun p => ¬ Blocked graph {5}ᶜ 5 stuck p.1 p.2) ∧
    ∃ c, ProperOn graph {5}ᶜ c ∧ ¬ Pin (signal F fun p => ¬ Blocked graph {5}ᶜ 5 c p.1 p.2) :=
  ⟨planar, (two_outcomes F).1, plane_signal graph planar 5 F⟩

end FourColorTheorem
