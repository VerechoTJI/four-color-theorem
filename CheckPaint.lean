import FourColorTheorem.Applications
import FourColorTheorem.Diamond
import Lean.Data.Json

/-!
# End-to-end tests from actual drawings

The witnesses below use only geometric input, the vertex order and
decidable adjacency. In particular, neither call passes the precomputed
icosahedron coloring to the search. Run with
`lake env lean --run CheckPaint.lean` to print the test data as JSON.
-/

namespace FourColorTheorem.Demo
open Lean

private def graphData {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (coords : Fin n → Grid.Point) : Json :=
  let vs := List.finRange n
  let edges := vs.flatMap fun x =>
    (vs.filter (fun y => decide (x < y ∧ G.Adj x y))).map (fun y => [x.val,y.val])
  Json.mkObj [
    ("positions", toJson (vs.map fun x => [(coords x).1, (coords x).2])),
    ("edges", toJson edges)]

private def colors {n : ℕ} (f : Fin n → Fin 4) := (List.finRange n).map (fun x => (f x).val)

section
open Icosahedron
local instance (x y : Fin 12) : Decidable (graph.Adj x y) :=
  inferInstanceAs (Decidable (edge x y))

private def order := (List.finRange 12).reverse

private theorem distinct : order.Nodup := List.nodup_reverse.mpr (List.nodup_finRange 12)
private theorem cover (x : Fin 12) : x ∈ order := List.mem_reverse.mpr (List.mem_finRange x)

def automatic := paint graph planar order distinct cover

def initial : Fin 3 ↪ Fin 4 :=
  ⟨![2,3,1], by intro i j eq; fin_cases i <;> fin_cases j <;> simp_all⟩

def fixed := paint_extending graph planar order distinct cover triangle is_triangle initial

example : ∀ x y, edge x y → automatic x ≠ automatic y := fun _ _ h => automatic.valid h

example : ∀ i, fixed.val (triangle i) = initial i :=
  fun i => (fixed.property.1 _ i rfl).symm

#guard colors automatic == colors coloring
#guard (colors fixed.val).take 3 == [2,3,1]
#guard ∀ x y, edge x y → automatic x ≠ automatic y
#guard ∀ x y, edge x y → fixed.val x ≠ fixed.val y

def firstGraph : Json := Json.mkObj [
  ("drawing", graphData graph positions),
  ("automatic", toJson (colors automatic)),
  ("fixed", toJson (colors fixed.val)),
  ("normalized", toJson (normalized.map colors))]
end

section
open Example
local instance (x y : Fin 6) : Decidable (graph.Adj x y) :=
  inferInstanceAs (Decidable (edge x y))

def deletionGraph : Json := Json.mkObj [
  ("drawing", graphData graph positions),
  ("before", toJson ((colors stuck).take 5)),
  ("after", toJson (colors good))]
end

private def palette (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :=
  (Enumeration.search G (fun _ _ => True) (0 : Fin 4) (List.finRange 4).reverse).map colors

#guard (palette Diamond.graph).length == 48
#guard (palette ⊤).length == 24

def allData : Json := Json.mkObj [
  ("diamond", Json.mkObj [("drawing", graphData Diamond.graph Diamond.positions),
    ("colorings", toJson (palette Diamond.graph))]),
  ("icosahedron", firstGraph),
  ("tetrahedron", Json.mkObj [
    ("drawing", graphData (⊤ : SimpleGraph (Fin 4)) Tetrahedron.positions),
    ("colorings", toJson (palette ⊤))]),
  ("deletion", deletionGraph)]

end FourColorTheorem.Demo

def main : IO Unit := IO.println FourColorTheorem.Demo.allData.compress
