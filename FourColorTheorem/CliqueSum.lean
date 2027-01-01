import FourColorTheorem.Separation
import FourColorTheorem.Clique
import FourColorTheorem.SplitClique

/-!
# A clique as the common boundary

The chromatic product formula now follows without division. In particular
the two graphs can be colored independently as long as their intersection
is a clique. We check the result on the triangular bipyramid.
-/

namespace FourColorTheorem
open scoped Classical
noncomputable section

namespace Separation
variable {V A B : Type} {k n : ℕ} (G : SimpleGraph V)

def fiberEquiv (u : Fin k → V) (t : Fin k ↪ Fin n) :
    Fiber G u t ≃ Clique.Extensions G u t where
  toFun c := ⟨c.1, by
    intro x i eq
    subst x
    exact (c.2 i).symm, fun _ _ h => c.1.valid h⟩
  invFun c := ⟨SimpleGraph.Coloring.mk c.1 (fun {x y} => c.2.2 x y),
    fun i => (c.2.1 _ i rfl).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem factor [Fintype V] (u : Fin k → V)
    (adj : ∀ i j, i ≠ j → G.Adj (u i) (u j)) (t : Fin k ↪ Fin n) :
    graphPartition G n = n.descFactorial k * ways G u t := by
  rw [Clique.factor G u adj t, ways, Nat.card_congr (fiberEquiv G u t)]

variable {G} (s : Separation G A B (Fin k)) [Fintype A] [Fintype B] [Fintype V]

/-- The falling factorial is the number of ways to color the common clique. -/
theorem clique_sum (seed : Fin n) (t : Fin k ↪ Fin n)
    (adj : ∀ i j, i ≠ j → G.Adj (s.boundary i) (s.boundary j)) :
    graphPartition G n * n.descFactorial k =
      graphPartition (G.comap s.left) n * graphPartition (G.comap s.right) n := by
  have right_adj : ∀ i j, i ≠ j → (G.comap s.right).Adj (s.r i) (s.r j) := by
    intro i j ne
    rw [SimpleGraph.comap_adj, ← s.shared, ← s.shared]
    exact adj i j ne
  rw [factor G s.boundary adj t, factor (G.comap s.left) s.l adj t,
      factor (G.comap s.right) s.r right_adj t, s.product seed]
  ring

theorem colorable (seed : Fin n) (t : Fin k ↪ Fin n)
    (adj : ∀ i j, i ≠ j → G.Adj (s.boundary i) (s.boundary j))
    (left : (G.comap s.left).Colorable n) (right : (G.comap s.right).Colorable n) :
    G.Colorable n := by
  have pos := Nat.mul_pos ((graph_partition_iff _ _).mpr left) ((graph_partition_iff _ _).mpr right)
  rw [← s.clique_sum seed t adj] at pos
  apply (graph_partition_iff _ _).mp
  by_contra no
  simp [Nat.eq_zero_of_not_pos no] at pos

end Separation

namespace SplitClique
local instance (x y : Fin 5) : Decidable (base.Adj x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ ¬ ends x y))

/-- The vertex sets are {0,1,2,3} and {1,2,3,4}. -/
def along_triangle : Separation base (Fin 4) (Fin 4) (Fin 3) where
  left := Fin.castSuccEmb
  right := Fin.succEmb 4
  l := Fin.succ
  r := Fin.castSucc
  shared := by decide +kernel
  overlap := by decide +kernel
  vertices := by decide +kernel
  edges := by decide +kernel

theorem left_complete : base.comap along_triangle.left = ⊤ := by
  apply SimpleGraph.ext
  have h : ∀ x y : Fin 4, base.Adj x.castSucc y.castSucc ↔ x ≠ y := by decide +kernel
  exact funext fun x => funext fun y => propext (h x y)

theorem right_complete : base.comap along_triangle.right = ⊤ := by
  apply SimpleGraph.ext
  have h : ∀ x y : Fin 4, base.Adj x.succ y.succ ↔ x ≠ y := by decide +kernel
  exact funext fun x => funext fun y => propext (h x y)

theorem count : graphPartition base 4 = 24 := by
  have tri : ∀ i j, i ≠ j → base.Adj (along_triangle.boundary i)
      (along_triangle.boundary j) := by decide +kernel
  have h := along_triangle.clique_sum (0 : Fin 4) Fin.castSuccEmb tri
  simp only [left_complete, right_complete, Tetrahedron.count,
    show (4 : ℕ).descFactorial 3 = 24 by decide] at h
  exact Nat.mul_right_cancel (by decide : 0 < 24) h

end SplitClique
end
end FourColorTheorem
