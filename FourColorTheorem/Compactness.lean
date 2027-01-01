import FourColorStudy.GraphTarget
import Mathlib.Combinatorics.Compactness

/-!
# Compactness for drawings

For every finite subset of vertices, restrict the drawing and color the
induced subgraph. Rado selection yields one function whose restriction
to each pair of vertices occurs in one of these finite colorings.
-/

namespace FourColorTheorem
open FourColorStudy

universe u

/-- The finite graph statement suffices even when the set of vertices is infinite. -/
theorem compactness_of_drawings (finiteCase : GraphFourColorStatement.{u})
    {V : Type u} (G : SimpleGraph V) (h : IsPlaneEmbeddable G) : G.Colorable 4 := by
  classical
  obtain ⟨drawing⟩ := h
  have finite_coloring (s : Finset V) :
      ∃ c : ↥s → Fin 4, ∀ ⦃u v : ↥s⦄, G.Adj u.1 v.1 → c u ≠ c v := by
    let inclusion : G.induce (s : Set V) →g G := ⟨Subtype.val, fun {_ _} h => h⟩
    exact finiteCase _ ⟨drawing.comap inclusion Subtype.val_injective⟩
  choose c hc using finite_coloring
  obtain ⟨k,hk⟩ := Finset.rado_selection_subtype (β := fun _ : V => Fin 4) c
  refine ⟨SimpleGraph.Coloring.mk k ?_⟩
  intro u v e
  let s : Finset V := {u,v}
  let x : s := ⟨u, by simp [s]⟩
  let y : s := ⟨v, by simp [s]⟩
  obtain ⟨t,hst,heq⟩ := hk s
  change k x ≠ k y
  rw [heq x, heq y]
  exact hc t e

end FourColorTheorem
