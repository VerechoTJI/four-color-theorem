import FourColorTheorem.Solver
import FourColorTheorem.Counts
import FourColorTheorem.Calibration

/-!
# Reproducible checks of the executable search

The complete list for the fixed triangle is short enough to inspect. Its
length and the count including all color permutations are proved in Counts.
The tests exercise empty input, success and failure. They are separate from
the four-color proof and do not use it as an oracle.
-/

open FourColorTheorem FourColorTheorem.Enumeration

namespace FourColorTheorem.Icosahedron

local instance (x y : Fin 12) : Decidable (graph.Adj x y) := inferInstanceAs (Decidable (edge x y))

def found := four graph (List.finRange 12).reverse (List.nodup_reverse.mpr (List.nodup_finRange _))
    (fun x => List.mem_reverse.mpr (List.mem_finRange x)) colored

theorem result_ok : ∀ x y, edge x y → found x ≠ found y := fun _ _ h => found.valid h

#eval (List.finRange 12).map found
#eval normalized.map (fun c => (List.finRange 12).map c)
#guard (List.finRange 12).map found == (List.finRange 12).map coloring
#guard normalized.length == 10
#print axioms result_ok
#print axioms Enumeration.succeeds
#print axioms Clique.factor
#print axioms coloring_count

end FourColorTheorem.Icosahedron

#guard (solve (⊤ : SimpleGraph (Fin 0)) (fun _ _ => True) (0 : Fin 4) []).isSome
#guard (solve (⊤ : SimpleGraph (Fin 4)) (fun _ _ => True) (0 : Fin 3) (List.finRange 4)).isNone
#guard (solve (⊤ : SimpleGraph (Fin 4)) (fun _ _ => True) (0 : Fin 4) (List.finRange 4)).isSome
#guard (solve (⊤ : SimpleGraph (Fin 5)) (fun _ _ => True) (0 : Fin 4) (List.finRange 5)).isNone
