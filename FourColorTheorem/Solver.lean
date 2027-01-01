import FourColorTheorem.Enumeration

/-!
# A terminating search for one coloring

The continuation asks for the first successful extension. Passing it to
the previous level lets us stop at a solution without constructing the
list of all solutions. Correctness follows by comparison with the complete
enumeration. The search may take exponential time.
-/

namespace FourColorTheorem.Enumeration

private theorem find_flatMap {α β γ : Type} (l : List α) (f : α → List β) (g : β → Option γ) :
    (l.flatMap f).findSome? g = l.findSome? (fun a => (f a).findSome? g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_cons]
    cases (f x).findSome? g <;> rfl

variable {V : Type} {n : ℕ} (G : SimpleGraph V) (allowed : V → Fin n → Prop)
  [DecidableEq V] [DecidableRel G.Adj] [decAllowed : ∀ x a, Decidable (allowed x a)]
  (base : Fin n)

def visit {α : Type} : List V → ((V → Fin n) → Option α) → Option α
  | [], next => next (fun _ => base)
  | v :: xs, next =>
      visit xs (fun c => (children G allowed v xs c).findSome? next)

theorem visit_eq {α : Type} (xs : List V) (next : (V → Fin n) → Option α) :
    visit G allowed base xs next = (search G allowed base xs).findSome? next := by
  induction xs generalizing next with
  | nil => simp [visit, search]
  | cons v xs ih => rw [visit, ih, search, find_flatMap]

def solve (xs : List V) : Option (V → Fin n) := visit G allowed base xs some

theorem solve_eq (xs : List V) :
    solve G allowed base xs = (search G allowed base xs).head? := by
  rw [solve, visit_eq]
  cases search G allowed base xs <;> rfl

variable {xs : List V} (distinct : xs.Nodup) (cover : ∀ x, x ∈ xs)

include distinct cover in
theorem sound {c : V → Fin n} (h : solve G allowed base xs = some c) :
    Satisfies G allowed c := by
  rw [solve_eq] at h
  have valid := ((mem_search G allowed base distinct c).mp (List.mem_of_head? h)).1
  exact ⟨fun x => valid.1 x (cover x), fun x y => valid.2 x (cover x) y (cover y)⟩

include distinct cover in
theorem succeeds :
    (solve G allowed base xs).isSome ↔ ∃ c, Satisfies G allowed c := by
  constructor
  · intro yes
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨c, sound G allowed base distinct cover hc⟩
  · rintro ⟨c,hc⟩
    have mem : c ∈ search G allowed base xs :=
      (mem_search G allowed base distinct c).mpr
        ⟨⟨fun x _ => hc.1 x, fun x _ y _ => hc.2 x y⟩, fun x h => (h (cover x)).elim⟩
    rw [solve_eq, Option.isSome_iff_ne_none, Ne, List.head?_eq_none_iff]
    exact List.ne_nil_of_mem mem

/-- Return a certified coloring when the givens have a solution. The
existence proof is erased when this function is run. -/
def witness (xs : List V) (distinct : xs.Nodup) (cover : ∀ x, x ∈ xs)
    (exists_c : ∃ c, Satisfies G allowed c) : {c // Satisfies G allowed c} :=
  let yes := (succeeds G allowed base distinct cover).mpr exists_c
  ⟨(solve G allowed base xs).get yes, sound G allowed base distinct cover
    (Option.some_get yes).symm⟩

/-- A search with all four colors allowed at every vertex. -/
def four (xs : List V) (distinct : xs.Nodup) (cover : ∀ x, x ∈ xs)
    (h : G.Colorable 4) : G.Coloring (Fin 4) :=
  let c := witness G (fun _ _ => True) (0 : Fin 4) xs distinct cover (by
    obtain ⟨d⟩ := h
    exact ⟨d, fun _ => trivial, fun _ _ e => d.valid e⟩)
  SimpleGraph.Coloring.mk c.1 fun {x y} => c.2.2 x y

end FourColorTheorem.Enumeration
