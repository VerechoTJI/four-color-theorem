import FourColorTheorem.Counting
import FourColorTheorem.Drawings
import Mathlib.Data.Fintype.Perm

/-!
# Checks on the coloring tensor

For a complete graph with as many colors as vertices, the ATG
contraction must return a factorial. The checks include the empty
graph and a planar graph that actually needs four colors.
-/

namespace FourColorTheorem
open scoped Classical
noncomputable section

def completeColoringEquiv (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).Coloring (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun c := Equiv.ofBijective c (Function.Injective.bijective_of_finite (by
    intro x y e
    by_contra ne
    exact c.valid (show (⊤ : SimpleGraph (Fin n)).Adj x y from ne) e))
  invFun f := SimpleGraph.Coloring.mk f fun h => f.injective.ne h
  left_inv _ := rfl
  right_inv _ := by ext; rfl

theorem complete_partition (n : ℕ) :
    graphPartition (⊤ : SimpleGraph (Fin n)) n = n.factorial := by
  rw [graph_partition_count, Nat.card_congr (completeColoringEquiv n),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

theorem empty_partition : graphPartition (⊤ : SimpleGraph (Fin 0)) 0 = 1 :=
  complete_partition 0

theorem Tetrahedron.count : graphPartition (⊤ : SimpleGraph (Fin 4)) 4 = 24 :=
  complete_partition 4

theorem Tetrahedron.no_three : graphPartition (⊤ : SimpleGraph (Fin 4)) 3 = 0 :=
  Nat.eq_zero_of_not_pos fun pos => needs_four ((graph_partition_iff _ _).mp pos)

theorem five_clique : ¬ (⊤ : SimpleGraph (Fin 5)).Colorable 4 := by
  intro h
  have hj := h.card_le_of_pairwise_adj (fun x : Fin 5 => x)
    (fun _ _ ne => ne)
  simp at hj

end
end FourColorTheorem
