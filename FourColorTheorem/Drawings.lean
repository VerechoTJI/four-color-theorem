import FourColorTheorem.StraightLine
import FourColorTheorem.Icosahedron
import FourColorTheorem.Example

/-!
# Examples checked against the geometric hypothesis

The proofs use only integer arithmetic and the straight-line criterion.
No coloring is needed to construct the drawings.
-/

namespace FourColorTheorem
open Grid FourColorStudy

namespace Icosahedron

def positions : Fin 12 → Point :=
  ![(60, 0), (0, 104), (120, 104), (85, 56), (58, 30), (33, 56),
    (63, 94), (91, 82), (69, 55), (47, 58), (27, 82), (59, 76)]

private theorem separated : ∀ (u : Fin 12) (i : Fin 5) (x : Fin 12) (j : Fin 5),
    let v := table u i
    let y := table x j
    0 ≤ det (positions u) (positions v) (positions x) * det (positions u) (positions v) (positions y) ∨
    0 ≤ det (positions x) (positions y) (positions u) * det (positions x) (positions y) (positions v) := by
  decide +kernel

theorem certificate : Certificate positions graph where
  injective := by
    have h : ∀ u v, positions u = positions v → u = v := by decide +kernel
    exact fun {_ _} => h _ _
  collinear := by
    have h : ∀ (u : Fin 12) (i : Fin 5) (w : Fin 12),
        det (positions u) (positions (table u i)) (positions w) = 0 →
        w = u ∨ w = table u i := by decide +kernel
    rintro u _ ⟨i,rfl⟩
    exact h u i
  same_side := by
    rintro u _ ⟨i,rfl⟩ x _ ⟨j,rfl⟩
    exact separated u i x j

theorem planar : IsPlaneEmbeddable graph := drawable certificate

end Icosahedron

namespace Example

local instance (u v : Fin 6) : Decidable (graph.Adj u v) := inferInstanceAs (Decidable (edge u v))

def positions : Fin 6 → Point :=
  ![(50,90), (47,65), (54,43), (49,22), (0,0), (100,0)]

theorem certificate : Certificate positions graph where
  injective := by
    have h : ∀ u v, positions u = positions v → u = v := by decide +kernel
    exact fun {_ _} => h _ _
  collinear := by decide +kernel
  same_side := by decide +kernel

theorem planar : IsPlaneEmbeddable graph := drawable certificate

end Example

namespace Tetrahedron

def positions : Fin 4 → Point := ![(0,0), (6,0), (0,6), (2,2)]

theorem certificate : Certificate positions (⊤ : SimpleGraph (Fin 4)) where
  injective := by
    have h : ∀ u v, positions u = positions v → u = v := by decide +kernel
    exact fun {_ _} => h _ _
  collinear := by decide +kernel
  same_side := by decide +kernel

theorem planar : IsPlaneEmbeddable (⊤ : SimpleGraph (Fin 4)) := drawable certificate

theorem needs_four : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  rintro ⟨c⟩
  have inj : Function.Injective c := fun _ _ eq => by
    by_contra ne
    exact c.valid (show (⊤ : SimpleGraph (Fin 4)).Adj _ _ from ne) eq
  have := Fintype.card_le_of_injective _ inj
  simp at this

end Tetrahedron
end FourColorTheorem
