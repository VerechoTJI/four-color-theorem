import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Poles

/-!
# Uniqueness of the SAC width

The cell poles and H generate the pole space. A linear functional on
all poles is therefore determined by the values of those generators.
This identifies the width independently of seam data.
-/

namespace FourColorTheorem
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

theorem width_ext (A B : Pole →ₗ[ℝ] ℝ)
    (cell : ∀ c : Cell, A c.pole = B c.pole) (infty : A H = B H) : A = B := by
  apply LinearMap.ext
  intro z
  refine Submodule.span_induction (p := fun x h => A ⟨x,h⟩ = B ⟨x,h⟩)
      ?_ ?_ ?_ ?_ z.property
  · rintro x (rfl | ⟨c,rfl⟩)
    · exact infty
    · exact cell c
  · exact (map_zero A).trans (map_zero B).symm
  · intro x y hx hy ax ay
    change A (⟨x,hx⟩ + ⟨y,hy⟩) = B (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add, map_add, ax, ay]
  · intro r x hx ax
    change A (r • (⟨x,hx⟩ : Pole)) = B (r • (⟨x,hx⟩ : Pole))
    rw [map_smul, map_smul, ax]

/-- Every SAC weight system agrees with any linear width having the
prescribed masses and archimedean normalization, on every pole. -/
theorem width_unique (W : Weights) (A : Pole →ₗ[ℝ] ℝ)
    (cell : ∀ c : Cell, A c.pole = c.mass) (infty : A H = 1) : W.width = A :=
  width_ext W.width A (fun c => (W.cell c).trans (cell c).symm) (W.width_H.trans infty.symm)

end FourColorTheorem
