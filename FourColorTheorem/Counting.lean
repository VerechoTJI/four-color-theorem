import FourColorTheorem.Faces
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Counting proper colorings by ATG restriction

Positivity suffices for the existence theorem. These equalities verify
the integer multiplicity as well. Reading both orientations of an edge
does not turn one coloring into two.
-/

namespace FourColorTheorem
open FourColor
open scoped Classical
noncomputable section

namespace ATG

theorem partition_count {D S : Type} [Fintype D] [Fintype S]
    (src dst : D → S) (C : Type) [Fintype C] :
    partition src dst C =
      Nat.card {c : S → C // ∀ d, c (src d) ≠ c (dst d)} := by
  rw [Nat.card_eq_fintype_card]
  simp only [partition, boundary_eq, Finset.sum_boole, Nat.cast_id, Fintype.card_subtype]

end ATG

/-- The tensor associated with a hypermap counts face-invariant dart colorings. -/
theorem count_colorings {D : Type} [Fintype D] (G : Hypermap D) :
    Z G = Nat.card {k // G.Coloring k} := by
  rw [Z, ATG.partition_count]
  exact Nat.card_congr (coloringEquiv G)

section Graph
variable {V : Type} [Fintype V] (G : SimpleGraph V)

abbrev Arc := {p : V × V // G.Adj p.1 p.2}

def graphPartition (n : ℕ) : ℕ :=
  ATG.partition (fun d : Arc G => d.val.1) (fun d => d.val.2) (Fin n)

theorem graph_partition_count (n : ℕ) :
    graphPartition G n = Nat.card (G.Coloring (Fin n)) := by
  rw [graphPartition, ATG.partition_count]
  apply Nat.card_congr
  exact {
    toFun := fun c => SimpleGraph.Coloring.mk c.1 fun {u v} e => c.2 ⟨(u,v),e⟩
    invFun := fun c => ⟨⇑c, fun d => c.valid d.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem graph_partition_iff (n : ℕ) : 0 < graphPartition G n ↔ G.Colorable n := by
  rw [graphPartition, ATG.partition_pos]
  exact ⟨fun ⟨c,h⟩ => ⟨SimpleGraph.Coloring.mk c fun {u v} e => h ⟨(u,v),e⟩⟩,
    fun ⟨c⟩ => ⟨⇑c,fun d => c.valid d.2⟩⟩

end Graph
end
end FourColorTheorem
