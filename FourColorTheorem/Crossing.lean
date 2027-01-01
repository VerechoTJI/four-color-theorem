import FourColorTheorem.Kempe

namespace FourColorTheorem
variable {V : Type} (G : SimpleGraph V) (S : Set V) (v : V)

/-- A walk whose steps have both ends in U. -/
def joins (U : Set V) (x y : V) : Prop :=
  Relation.ReflTransGen (fun i j => i ∈ U ∧ j ∈ U ∧ G.Adj i j) x y

/-- Two vertex-disjoint connections for the pairing 02 and 13. -/
def Crossing (n : Fin 4 → V) : Prop :=
  ∃ U ⊆ S, joins G U (n 0) (n 2) ∧ joins G (S \ U) (n 1) (n 3)

def neighbors (x : V) : Prop := x ∈ S ∧ G.Adj v x

/-- In a locked coloring, four neighbors must have four different colors.
The two complementary pairs then supply disjoint paths. -/
theorem crossing_of_locked (c : V → Fin 4)
    (lock : ∀ a b, Blocked G S v c a b) (n : Fin 4 → V)
    (cover : ∀ x, neighbors G S v x → ∃ i, n i = x) : Crossing G S n := by
  have surj : Function.Surjective (c ∘ n) := by
    intro i
    obtain ⟨y, hy, e, ey, _⟩ := lock i i
    obtain ⟨j, rfl⟩ := cover y ⟨hy, e⟩
    exact ⟨j, ey⟩
  have inj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj, rfl⟩).1
  have unique (i : Fin 4) (x : V) (hx : x ∈ S) (e : G.Adj v x)
      (h : c x = c (n i)) : x = n i := by
    obtain ⟨j, rfl⟩ := cover x ⟨hx, e⟩
    exact congrArg n (inj h)
  have path (i j : Fin 4) :
      Relation.ReflTransGen (Step G S c (c (n i)) (c (n j))) (n i) (n j) := by
    obtain ⟨y, hy, ey, cy, x, hx, ex, cx, h⟩ := lock (c (n i)) (c (n j))
    rw [unique i x hx ex cx, unique j y hy ey cy] at h
    exact h
  let U := {x | x ∈ S ∧ (c x = c (n 0) ∨ c x = c (n 2))}
  refine ⟨U, fun _ h => h.1, ?_, ?_⟩
  · exact Relation.ReflTransGen.mono (r := Step G S c (c (n 0)) (c (n 2)))
      (p := fun i j => i ∈ U ∧ j ∈ U ∧ G.Adj i j)
      (fun _ _ h => ⟨⟨h.1, h.2.2.2.1⟩, ⟨h.2.1, h.2.2.2.2⟩, h.2.2.1⟩) _ _ (path 0 2)
  · have other (x : V) (hx : x ∈ S) (k : c x = c (n 1) ∨ c x = c (n 3)) :
        x ∈ S \ U := by
      refine ⟨hx, fun h => ?_⟩
      rcases k with k | k <;> rcases h.2 with l | l <;>
        have eq := inj (k.symm.trans l) <;> contradiction
    exact Relation.ReflTransGen.mono (r := Step G S c (c (n 1)) (c (n 3)))
      (p := fun i j => i ∈ S \ U ∧ j ∈ S \ U ∧ G.Adj i j)
      (fun x y h => ⟨other x h.1 h.2.2.2.1, other y h.2.1 h.2.2.2.2, h.2.2.1⟩) _ _ (path 1 3)


/-- A structural test independent of any choice of colors. -/
def Removable : Prop :=
  (¬ ∃ f : Fin 4 → V, Function.Injective f ∧ ∀ i, neighbors G S v (f i)) ∨
  (∃ n : Fin 4 → V, (∀ x, neighbors G S v x → ∃ i, n i = x) ∧ ¬ Crossing G S n)

theorem not_removable_of_locked (c : V → Fin 4)
    (lock : ∀ a b, Blocked G S v c a b) : ¬ Removable G S v := by
  rintro (small | ⟨n, cover, no⟩)
  · have witnesses (i : Fin 4) : ∃ y, neighbors G S v y ∧ c y = i := by
      obtain ⟨y, hy, e, ey, _⟩ := lock i i
      exact ⟨y, ⟨hy, e⟩, ey⟩
    choose f hf using witnesses
    exact small ⟨f, Function.LeftInverse.injective (g := c) (fun i => (hf i).2),
      fun i => (hf i).1⟩
  · exact no (crossing_of_locked G S v c lock n cover)

/-- Four colors suffice if each nonempty induced subgraph has a removable vertex. -/
theorem colorable_of_removable [Fintype V]
    (peel : ∀ T : Finset V, T.Nonempty → ∃ w ∈ T, Removable G (↑T \ {w}) w) :
    G.Colorable 4 := by
  by_contra bad
  obtain ⟨T, ht, critical⟩ := minimal_obstruction G bad
  obtain ⟨w, hw, ready⟩ := peel T ht
  obtain ⟨⟨f, hf⟩, lock⟩ := critical w hw
  exact not_removable_of_locked G _ w f (lock f hf) ready

/-- Every ordering with at most three earlier neighbors per vertex passes the test. -/
theorem colorable_of_order [Fintype V] (rank : V → ℕ)
    (few : ∀ w, ¬ ∃ f : Fin 4 → V, Function.Injective f ∧
      ∀ i, rank (f i) ≤ rank w ∧ G.Adj w (f i)) : G.Colorable 4 := by
  apply colorable_of_removable
  intro T ht
  obtain ⟨w, hw, top⟩ := Finset.exists_max_image T rank ht
  refine ⟨w, hw, Or.inl ?_⟩
  rintro ⟨f, inj, hf⟩
  exact few w ⟨f, inj, fun i => ⟨top _ (hf i).1.1, (hf i).2⟩⟩

end FourColorTheorem
