import OAI.NumberTheory.Transcendence.Tensor.Layout

/-!
# Joining compatible partial assignments

An ATG layout permits independent choices at different sites. Consequently a
product of site-local tests has a nonzero entry as soon as each test does.
We apply this to the two sets of dart labels along a patch boundary.
-/

namespace FourColorTheorem.ATG
open OAI.NumberTheory.Transcendence.Tensor

/-- Support of a product of local factors on an ATG layout. A seed also
handles the case of an empty set of sites. -/
theorem local_product {S X : Type} [Fintype S] (L : Layout S X) (seed : X)
    (T : S → X → ℕ) (locality : ∀ s, L.At s (T s)) :
    (∃ x, (∏ s, T s x) ≠ 0) ↔ ∀ s, ∃ x, T s x ≠ 0 := by
  constructor
  · rintro ⟨x,hx⟩ s
    exact ⟨x, (Finset.prod_ne_zero_iff.mp hx) s (Finset.mem_univ _)⟩
  · intro h
    choose x hx using h
    obtain ⟨a, ha⟩ := L.glue seed x
    refine ⟨a, Finset.prod_ne_zero_iff.mpr ?_⟩
    intro s _
    rw [locality s _ _ (ha s)]
    exact hx s

/-- Both pieces may prescribe the same site. At those sites we must check
agreement before the product rule can apply. Finite reindexing keeps the
ATG layout small even for a dart set in a higher universe. -/
theorem amalgamate {D A B : Type*} {C : Type} [Finite D] (defaultColor : C)
    {left : A → D} {right : B → D}
    (hl : Function.Injective left) (hr : Function.Injective right)
    (a : A → C) (b : B → C)
    (agree : ∀ i j, left i = right j → a i = b j) :
    ∃ k : D → C, (∀ j, k (right j) = b j) ∧ ∀ i, k (left i) = a i := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin D
  let L := Layout.pi fun i : Fin n => Layout.atom i C
  let accepts (s : Fin n) (c : C) :=
    (∀ i, e (left i) = s → c = a i) ∧ (∀ j, e (right j) = s → c = b j)
  let test (s : Fin n) (x : Fin n → C) : ℕ := if accepts s (x s) then 1 else 0
  have atSite (s : Fin n) : L.At s (test s) := by
    intro x y h
    have eq : x s = y s := h s rfl
    simp only [test, eq]
  have possible (s : Fin n) : ∃ c, accepts s c := by
    by_cases l : ∃ i, e (left i) = s
    · obtain ⟨i, rfl⟩ := l
      exact ⟨a i, fun i' h => congrArg a (hl (e.injective h.symm)),
        fun j h => agree i j (e.injective h.symm)⟩
    have off (i) (h : e (left i) = s) : False := l ⟨i,h⟩
    by_cases r : ∃ j, e (right j) = s
    · obtain ⟨j,hj⟩ := r
      exact ⟨b j, fun i h => (off i h).elim,
        fun j' h => congrArg b (hr (e.injective (hj.trans h.symm)))⟩
    exact ⟨defaultColor, fun i h => (off i h).elim, fun j h => (r ⟨j,h⟩).elim⟩
  have entry (s : Fin n) : ∃ x, test s x ≠ 0 := by
    obtain ⟨c,h⟩ := possible s
    exact ⟨fun _ => c, by simp [test,h]⟩
  obtain ⟨x,hx⟩ := (local_product L (fun _ => defaultColor) test atSite).mpr entry
  have sound (s : Fin n) : accepts s (x s) := by
    by_contra h
    exact Finset.prod_ne_zero_iff.mp hx s (Finset.mem_univ _) (by simp [test,h])
  exact ⟨x ∘ e, fun j => (sound _).2 j rfl, fun i => (sound _).1 i rfl⟩

end FourColorTheorem.ATG
