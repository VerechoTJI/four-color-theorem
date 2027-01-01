import FourColorTheorem.Counting
import FourColorTheorem.FinitePoints
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Coloring equations and dimension

For a finite field of size q, an edge requires (Xᵤ - Xᵥ)^(q-1) = 1.
Both orientations are included, just as in the ATG contraction.
We add Xᵥ^q = Xᵥ to account for the field of definition. The resulting
coordinate algebra has dimension equal to the coloring count.
-/

namespace FourColorTheorem.ColorAlgebra
open MvPolynomial FinitePoints
open scoped Classical
noncomputable section

variable {V : Type} (G : SimpleGraph V)
variable (K : Type) [Field K] [Fintype K]

def equations : Set (MvPolynomial V K) :=
  Set.range fun d : Arc G =>
    (X d.1.1 - X d.1.2 : MvPolynomial V K) ^ (Fintype.card K - 1) - 1

abbrev coordinateRing := MvPolynomial V K ⧸ relations (equations G K)

theorem edge_iff {x y : K} : (x - y) ^ (Fintype.card K - 1) = 1 ↔ x ≠ y := by
  constructor
  · rintro h rfl
    have pos : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    rw [sub_self, zero_pow pos.ne'] at h
    exact zero_ne_one h
  · exact fun ne => FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr ne)

theorem points_iff (c : V → K) :
    (∀ p ∈ equations G K, eval c p = 0) ↔ ∀ x y, G.Adj x y → c x ≠ c y := by
  have at_edge (d : Arc G) :
      eval c ((X d.1.1 - X d.1.2 : MvPolynomial V K) ^ (Fintype.card K - 1) - 1) = 0 ↔
        c d.1.1 ≠ c d.1.2 := by
    rw [map_sub, map_pow, map_sub, eval_X, eval_X, map_one, sub_eq_zero, edge_iff]
  constructor
  · intro valid x y adj
    exact (at_edge ⟨(x,y), adj⟩).mp (valid _ ⟨_,rfl⟩)
  · rintro ok _ ⟨d,rfl⟩
    exact (at_edge d).mpr (ok _ _ d.2)

def pointColoring {n : ℕ} (e : K ≃ Fin n) :
    Points (equations G K) ≃ G.Coloring (Fin n) where
  toFun c := SimpleGraph.Coloring.mk (e ∘ c.val) fun {x y} adj =>
    e.injective.ne ((points_iff G K _).mp c.2 x y adj)
  invFun c := ⟨e.symm ∘ c, (points_iff G K _).mpr fun _ _ adj => e.symm.injective.ne (c.valid adj)⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    exact e.symm_apply_apply _
  right_inv c := by
    ext x : 1
    exact e.apply_symm_apply _

theorem dimension_eq_partition [Fintype V] {n : ℕ} (order : Fintype.card K = n) :
    Module.finrank K (coordinateRing G K) = graphPartition G n := by
  rw [graph_partition_count]
  refine (dimension (equations G K)).trans ?_
  exact Nat.card_congr (pointColoring G K (Fintype.equivFinOfCardEq order))

/-- A concrete four-element field. -/
abbrev Four := GaloisField 2 2

local instance : Fintype Four := Fintype.ofFinite Four

theorem card_four : Fintype.card Four = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  decide

abbrev fourRing := coordinateRing G Four

theorem dimension_four [Fintype V] :
    Module.finrank Four (fourRing G) = graphPartition G 4 :=
  dimension_eq_partition G Four card_four

theorem equations_iff :
    (∃ c : V → Four, ∀ x y, G.Adj x y → (c x - c y) ^ 3 = 1) ↔ G.Colorable 4 := by
  let e := Fintype.equivFinOfCardEq card_four
  have h (x y : Four) : (x - y) ^ 3 = 1 ↔ x ≠ y := by
    simpa only [card_four] using edge_iff Four (x := x) (y := y)
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨SimpleGraph.Coloring.mk (e ∘ c) fun {x y} adj =>
      e.injective.ne ((h _ _).mp (hc x y adj))⟩
  · rintro ⟨c⟩
    exact ⟨e.symm ∘ c, fun _ _ adj => (h _ _).mpr (e.symm.injective.ne (c.valid adj))⟩

end
end FourColorTheorem.ColorAlgebra
