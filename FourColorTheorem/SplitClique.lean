import FourColorTheorem.Calibration
import FourColorTheorem.JointColoring

/-!
# A test for the common-coloring criterion

The triangular bipyramid is the five-clique with one edge deleted.
It admits a plane drawing. So does the deleted edge by itself. The
two tests have nonempty supports, yet their supports are disjoint.
-/

namespace FourColorTheorem.SplitClique
open Grid FourColorStudy
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

def ends (u v : Fin 5) : Prop := (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)

instance (u v : Fin 5) : Decidable (ends u v) := by unfold ends; infer_instance

def base : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬ ends u v
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def extra : SimpleGraph (Fin 5) where
  Adj := ends
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

local instance (x y : Fin 5) : Decidable (base.Adj x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ ¬ ends x y))
local instance (x y : Fin 5) : Decidable (extra.Adj x y) :=
  inferInstanceAs (Decidable (ends x y))

def positions : Fin 5 → Point := ![(50,90), (0,0), (100,0), (52,50), (48,25)]

private theorem positions_inj : Function.Injective positions := by
  have h : ∀ u v, positions u = positions v → u = v := by decide +kernel
  exact fun {_ _} => h _ _

theorem planar_base : IsPlaneEmbeddable base :=
  drawable (p := positions) ⟨positions_inj, by decide +kernel, by decide +kernel⟩

theorem planar_extra : IsPlaneEmbeddable extra :=
  drawable (p := positions) ⟨positions_inj, by decide +kernel, by decide +kernel⟩

theorem union_eq : base ⊔ extra = ⊤ := by
  apply SimpleGraph.ext
  have h : ∀ u v, (base.Adj u v ∨ extra.Adj u v) ↔ u ≠ v := by decide +kernel
  exact funext fun u => funext fun v => propext (h u v)

/-- Independent witnesses and a direct obstruction to simultaneous satisfaction. -/
theorem disjoint_tests (F : Level) :
    ¬ Pin (coloringPole F base 4) ∧ ¬ Pin (coloringPole F extra 4) ∧
    ∀ z : Time, (coloringPole F base 4).val (.inr z) *
      (coloringPole F extra 4).val (.inr z) = 0 := by
  refine ⟨(coloringPole_iff F base 4).mp ?_, (coloringPole_iff F extra 4).mp ?_, ?_⟩
  · let a : Fin 5 → Fin 4 := ![0,1,2,3,0]
    have valid : ∀ u v, base.Adj u v → a u ≠ a v := by decide +kernel
    exact ⟨SimpleGraph.Coloring.mk a fun {u v} => valid u v⟩
  · let b : Fin 5 → Fin 4 := ![0,0,0,0,1]
    have valid : ∀ u v, extra.Adj u v → b u ≠ b v := by decide +kernel
    exact ⟨SimpleGraph.Coloring.mk b fun {u v} => valid u v⟩
  · intro z
    by_contra ne
    have impossible := (overlap_iff F base extra 4).mpr ⟨z,ne⟩
    rw [union_eq] at impossible
    exact five_clique impossible

end FourColorTheorem.SplitClique
