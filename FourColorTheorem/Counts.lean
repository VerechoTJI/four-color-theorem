import FourColorTheorem.Clique
import FourColorTheorem.Icosahedron

/-!
# A nontrivial numerical check

On the icosahedral graph, fix the colors of the triangle 0, 1, 2.
The proof computes the size of the fiber. The factor for all assignments
of distinct colors to the triangle is then 4 × 3 × 2.
-/

namespace FourColorTheorem.Icosahedron
open Enumeration Clique

local instance (x y : Fin 12) : Decidable (graph.Adj x y) := inferInstanceAs (Decidable (edge x y))

def triangle : Fin 3 → Fin 12 := ![0, 1, 2]

theorem is_triangle : ∀ i j, i ≠ j → graph.Adj (triangle i) (triangle j) := by decide +kernel

def normalized : List (Fin 12 → Fin 4) :=
  search graph (pins triangle Fin.castSuccEmb) 0 (List.finRange 12).reverse

set_option maxHeartbeats 3000000 in
theorem normalized_count : normalized.length = 10 := by decide +kernel

theorem count : graphPartition graph 4 = 240 := by
  have eq := Clique.compute graph triangle is_triangle (Fin.castSuccEmb (n := 3)) 0
    (List.nodup_reverse.mpr (List.nodup_finRange 12)) (fun x => List.mem_reverse.mpr (List.mem_finRange x))
  change graphPartition graph 4 = 4 * 3 * 2 * normalized.length at eq
  rw [eq, normalized_count]

theorem coloring_count : Nat.card (graph.Coloring (Fin 4)) = 240 :=
  (graph_partition_count graph 4).symm.trans count

end FourColorTheorem.Icosahedron
