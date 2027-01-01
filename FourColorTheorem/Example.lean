import FourColorTheorem.Signal

namespace FourColorTheorem.Example
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

/-- Join of the path 0–1–2–3 and the edge 4–5. -/
def edge (x y : Fin 6) : Prop :=
  x ≠ y ∧ (4 ≤ x.val ∨ 4 ≤ y.val ∨ x.val + 1 = y.val ∨ y.val + 1 = x.val)

instance (x y : Fin 6) : Decidable (edge x y) := by unfold edge; infer_instance

def graph : SimpleGraph (Fin 6) where
  Adj := edge
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def stuck (x : Fin 6) : Fin 4 :=
  if x = 4 then 1 else if x = 1 then 2 else if x = 2 then 3 else 0

def good (x : Fin 6) : Fin 4 :=
  if x = 5 then 0 else if x = 4 then 1 else if x = 0 ∨ x = 2 then 2 else 3

theorem deletion : ProperOn graph {5}ᶜ stuck := by
  have h : ∀ x y : Fin 6, x ≠ 5 → y ≠ 5 → edge x y → stuck x ≠ stuck y := by decide
  exact fun {x y} => h x y

theorem locked (a b : Fin 4) : Blocked graph {5}ᶜ 5 stuck a b := by
  have h : ∀ i j : Fin 4, ∃ x y : Fin 6, x ≠ 5 ∧ y ≠ 5 ∧ edge 5 x ∧ edge 5 y ∧
      stuck x = i ∧ stuck y = j ∧ (x = y ∨ edge x y) := by decide
  obtain ⟨x, y, hx, hy, ex, ey, ax, by', e⟩ := h a b
  refine ⟨y, hy, ey, by', x, hx, ex, ax, ?_⟩
  rcases e with rfl | e
  · exact .refl
  · exact .single ⟨hx, hy, e, .inl ax, .inr by'⟩

theorem still_colorable : graph.Colorable 4 := by
  have h : ∀ x y, edge x y → good x ≠ good y := by decide
  exact ⟨SimpleGraph.Coloring.mk good (fun {x y} => h x y)⟩

theorem two_outcomes (F : Level) :
    Pin (signal F fun p => ¬ Blocked graph {5}ᶜ 5 stuck p.1 p.2) ∧
    ¬ Pin (signal F fun p => ¬ Blocked graph {5}ᶜ 5 good p.1 p.2) := by
  constructor
  · exact (pin_iff F _).mpr fun p h => h (locked p.1 p.2)
  · intro h
    apply (pin_iff F _).mp h (0, 1)
    rintro ⟨_, _, _, _, x, hx, _, ex, _⟩
    exact (show ∀ y : Fin 6, y ≠ 5 → good y ≠ 0 by decide) x hx ex

end FourColorTheorem.Example
