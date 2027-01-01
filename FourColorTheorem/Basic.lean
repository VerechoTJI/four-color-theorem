import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace FourColorTheorem

/-- A graph with at most four vertices can give each vertex a distinct color. -/
theorem fourColorable_of_card_le_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 4) : G.Colorable 4 :=
  SimpleGraph.Colorable.mono h (SimpleGraph.colorable_of_fintype G)

end FourColorTheorem
