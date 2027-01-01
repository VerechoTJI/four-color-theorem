import FourColorTheorem.Counting
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange

/-!
# Computing restricted coloring counts

A list of distinct vertices is processed from right to left. Each vertex
has its own predicate on colors, which can in particular encode a fixed
boundary coloring. Extend a partial assignment only when the new vertex
respects its predicate and every edge to a previously processed vertex.
The value off the current list is fixed to the initial color, so different
partial assignments cannot produce the same extension.
-/

namespace FourColorTheorem.Enumeration
variable {V : Type} {n : ℕ} (G : SimpleGraph V) (allowed : V → Fin n → Prop)

/-- Edge and palette constraints for a list of vertices. -/
def Valid (xs : List V) (c : V → Fin n) : Prop :=
  (∀ x ∈ xs, allowed x (c x)) ∧
  ∀ x ∈ xs, ∀ y ∈ xs, G.Adj x y → c x ≠ c y

def Satisfies (c : V → Fin n) : Prop :=
  (∀ x, allowed x (c x)) ∧ ∀ x y, G.Adj x y → c x ≠ c y

variable [DecidableEq V] [DecidableRel G.Adj] [decAllowed : ∀ x a, Decidable (allowed x a)]

def children (v : V) (xs : List V) (c : V → Fin n) : List (V → Fin n) :=
  ((List.finRange n).filter fun a =>
    decide (allowed v a) && xs.all fun w => decide (G.Adj v w → a ≠ c w)).map
      (fun a => Function.update c v a)

def search (base : Fin n) : List V → List (V → Fin n)
  | [] => [fun _ => base]
  | v :: xs => (search base xs).flatMap (children G allowed v xs)

theorem mem_children (v : V) (xs : List V) (c d : V → Fin n) :
    d ∈ children G allowed v xs c ↔
      ∃ a, (allowed v a ∧ ∀ w ∈ xs, G.Adj v w → a ≠ c w) ∧ Function.update c v a = d := by
  simp [children, List.mem_finRange, imp_iff_not_or]

variable (base : Fin n)

theorem mem_search {xs : List V} (distinct : xs.Nodup) (c : V → Fin n) :
    c ∈ search G allowed base xs ↔
      Valid G allowed xs c ∧ ∀ x, x ∉ xs → c x = base := by
  induction xs generalizing c with
  | nil => simp [search, Valid, funext_iff]
  | cons v xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have ne : ∀ {x}, x ∈ xs → x ≠ v := fun h e => fresh (e ▸ h)
    rw [search, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hc⟩
      obtain ⟨a, ⟨ok, adj⟩, rfl⟩ := (mem_children G allowed _ _ _ _).mp hc
      obtain ⟨⟨adm, prev⟩, off⟩ := (ih tail p).mp hp
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using ok
        · rw [Function.update_of_ne (ne hx)]
          exact adm _ hx
      · intro x hx y hy edge
        rcases List.mem_cons.mp hx with ex | hx <;>
          rcases List.mem_cons.mp hy with ey | hy
        · exact False.elim (edge.ne (ex.trans ey.symm))
        · subst x
          rw [Function.update_self, Function.update_of_ne (ne hy)]
          exact adj _ hy edge
        · subst y
          rw [Function.update_of_ne (ne hx), Function.update_self]
          exact (adj _ hx edge.symm).symm
        · rw [Function.update_of_ne (ne hx), Function.update_of_ne (ne hy)]
          exact prev _ hx _ hy edge
      · intro x hx
        simp only [List.mem_cons, not_or] at hx
        rw [Function.update_of_ne hx.1, off x hx.2]
    · rintro ⟨⟨adm, proper⟩, off⟩
      let p := Function.update c v base
      have keep (x) (hx : x ∈ xs) : p x = c x := Function.update_of_ne (ne hx) _ _
      refine ⟨p, (ih tail p).mpr ⟨⟨?_, ?_⟩, ?_⟩, (mem_children G allowed _ _ _ _).mpr ?_⟩
      · intro x hx
        rw [keep x hx]
        exact adm x (.tail _ hx)
      · intro x hx y hy
        rw [keep x hx, keep y hy]
        exact proper _ (.tail _ hx) _ (.tail _ hy)
      · intro x hx
        by_cases e : x = v
        · subst x
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne e _ _).trans (off x (by simp [e, hx]))
      · refine ⟨c v, ⟨adm _ (.head _), ?_⟩, ?_⟩
        · intro w hw
          rw [keep w hw]
          exact proper _ (.head _) _ (.tail _ hw)
        · exact (Function.update_idem _ _ _).trans (Function.update_eq_self _ _)

theorem search_nodup {xs : List V} (distinct : xs.Nodup) :
    (search G allowed base xs).Nodup := by
  induction xs with
  | nil => simp [search]
  | cons v xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [search, List.nodup_flatMap]
    constructor
    · intro c _
      apply List.Nodup.map _ ((List.nodup_finRange n).filter _)
      intro a b eq
      simpa using congrFun eq v
    · apply List.Pairwise.imp_of_mem _ (ih tail)
      intro p q hp hq diff d pd qd
      obtain ⟨a, _, rfl⟩ := (mem_children G allowed _ _ _ _).mp pd
      obtain ⟨b, _, eq⟩ := (mem_children G allowed _ _ _ _).mp qd
      apply diff
      funext w
      by_cases e : w = v
      · subst w
        rw [((mem_search G allowed base tail p).mp hp).2 _ fresh,
            ((mem_search G allowed base tail q).mp hq).2 _ fresh]
      · simpa only [Function.update_of_ne e] using congrFun eq.symm w

/-- Every satisfying assignment appears exactly once. -/
theorem count [Fintype V] {xs : List V} (distinct : xs.Nodup) (cover : ∀ x, x ∈ xs) :
    Nat.card {c // Satisfies G allowed c} = (search G allowed base xs).length := by
  classical
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup (search_nodup G allowed base distinct)]
  apply Fintype.card_of_subtype
  intro c
  simp only [List.mem_toFinset, mem_search G allowed base distinct, Valid, Satisfies]
  simp [cover]

end FourColorTheorem.Enumeration
