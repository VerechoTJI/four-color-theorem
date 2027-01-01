import FourColorTheorem.Separation
import FourColorTheorem.Clique

/-!
# Counting boundary colorings by the number of extensions

A boundary assignment must satisfy the edges of the boundary itself.
We compute the number with exactly k extensions to the whole piece,
including the case k = 0. The fiber is the one used by the ATG gluing
formula. No hypothesis about the shape of the boundary is needed.
-/

namespace FourColorTheorem.BoundaryCounts
open Enumeration Separation
variable {V I : Type} (G : SimpleGraph V) (u : I → V) {n : ℕ}

def prescribed (b : I → Fin n) (v : V) (a : Fin n) : Prop :=
  ∀ i, u i = v → b i = a

def allColors (_ : I) (_ : Fin n) : Prop := True

instance (i : I) (a : Fin n) : Decidable (allColors i a) := isTrue True.intro

instance [Fintype I] [DecidableEq V] (b : I → Fin n) (v : V) (a : Fin n) :
    Decidable (prescribed u b v a) := by unfold prescribed; infer_instance

/-- A valid coloring of the induced boundary with exactly k extensions. -/
def HasCount (n k : ℕ) (b : I → Fin n) : Prop :=
  (∀ i j, G.Adj (u i) (u j) → b i ≠ b j) ∧ ways G u b = k

noncomputable def multiplicity (n k : ℕ) : ℕ := Nat.card {b // HasCount G u n k b}

/-! ### Color symmetry of the fibers -/

theorem ways_rename (σ : Equiv.Perm (Fin n)) (b : I → Fin n) :
    ways G u (σ ∘ b) = ways G u b := by
  symm
  exact Nat.card_congr {
    toFun := fun c => ⟨SimpleGraph.Coloring.mk (σ ∘ c.1) (fun h => σ.injective.ne (c.1.valid h)),
      fun i => congrArg σ (c.2 i)⟩
    invFun := fun c => ⟨SimpleGraph.Coloring.mk (σ.symm ∘ c.1)
      (fun h => σ.symm.injective.ne (c.1.valid h)),
      fun i => (congrArg σ.symm (c.2 i)).trans (σ.symm_apply_apply (b i))⟩
    left_inv := by
      intro c
      apply Subtype.ext
      ext x : 1
      exact σ.symm_apply_apply (c.1 x)
    right_inv := by
      intro c
      apply Subtype.ext
      ext x : 1
      exact σ.apply_symm_apply (c.1 x) }

theorem rename {b : I → Fin n} {k : ℕ} (h : HasCount G u n k b)
    (σ : Equiv.Perm (Fin n)) : HasCount G u n k (σ ∘ b) :=
  ⟨fun i j e => σ.injective.ne (h.1 i j e), (ways_rename G u σ b).trans h.2⟩

variable {r : ℕ} (w : Fin r → I) (clique : ∀ i j, i ≠ j → G.Adj (u (w i)) (u (w j)))

def read {k : ℕ} (b : {b // HasCount G u n k b}) : Fin r ↪ Fin n :=
  ⟨b.1 ∘ w, fun {i j} eq => by
    by_contra h
    exact b.2.1 _ _ (clique i j h) eq⟩

abbrev Pinned (t : Fin r ↪ Fin n) (k : ℕ) :=
  {b : I → Fin n // (∀ i, b (w i) = t i) ∧ HasCount G u n k b}

noncomputable def same_size (k : ℕ) (a t : Fin r ↪ Fin n) :
    {b : {b // HasCount G u n k b} // read G u w clique b = a} ≃ Pinned G u w t k := by
  let ex := Equiv.Perm.exists_extending_pair a t a.injective t.injective
  let σ := Classical.choose ex
  have hσ : ∀ i, σ (a i) = t i := Classical.choose_spec ex
  refine {
    toFun := fun b => ⟨σ ∘ b.1.1, ?_, rename G u b.1.2 σ⟩
    invFun := fun b => ⟨⟨σ.symm ∘ b.1, rename G u b.2.2 σ.symm⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i
    have eq : b.1.1 (w i) = a i := congrArg (fun p : Fin r ↪ Fin n => p i) b.2
    exact (congrArg σ eq).trans (hσ i)
  · apply Function.Embedding.ext
    intro i
    change σ.symm (b.1 (w i)) = a i
    rw [b.2.1, ← hσ, σ.symm_apply_apply]
  · intro b
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact σ.symm_apply_apply (b.1.1 i)
  · intro b
    apply Subtype.ext
    funext i
    exact σ.apply_symm_apply (b.1 i)

include clique in
theorem normalize [Fintype I] (t : Fin r ↪ Fin n) (k : ℕ) :
    multiplicity G u n k = n.descFactorial r * Nat.card (Pinned G u w t k) := by
  classical
  let e : {b // HasCount G u n k b} ≃ (Fin r ↪ Fin n) × Pinned G u w t k :=
    (Equiv.sigmaFiberEquiv (read G u w clique (n := n) (k := k))).symm.trans
      ((Equiv.sigmaCongrRight fun a => same_size G u w clique k a t).trans
        (Equiv.sigmaEquivProd _ _))
  rw [multiplicity, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin r ↪ Fin n), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableRel G.Adj]
  [DecidableEq I] (seed : Fin n) (vs : List V) (is : List I)

def completions (b : I → Fin n) : ℕ :=
  (search G (prescribed u b) seed vs).length

omit [DecidableEq I] in
theorem completions_eq (dv : vs.Nodup) (hv : ∀ v, v ∈ vs) (b : I → Fin n) :
    completions G u seed vs b = ways G u b := by
  rw [completions, ← Enumeration.count G (prescribed u b) seed dv hv, ways]
  apply Nat.card_congr
  exact {
    toFun := fun c => ⟨SimpleGraph.Coloring.mk c.1 (fun h => c.2.2 _ _ h),
      fun i => (c.2.1 (u i) i rfl).symm⟩
    invFun := fun c => ⟨c.1, fun _ i e => e ▸ (c.2 i).symm, fun _ _ h => c.1.valid h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The histogram input has one entry for each valid boundary coloring. -/
def sizes : List ℕ :=
  (search (G.comap u) allColors seed is).map (completions G u seed vs)

theorem count_sizes (dv : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (di : is.Nodup) (hi : ∀ i, i ∈ is) (k : ℕ) :
    (sizes G u seed vs is).count k = multiplicity G u n k := by
  classical
  let bs := search (G.comap u) allColors seed is
  have nd : bs.Nodup := search_nodup _ _ _ di
  have eq : (sizes G u seed vs is).count k =
      (bs.filter fun b => completions G u seed vs b == k).length := by
    change (bs.map _).count k = _
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [eq, multiplicity, Nat.card_eq_fintype_card,
    ← List.toFinset_card_of_nodup (nd.filter _)]
  symm
  apply Fintype.card_of_subtype
  intro b
  simp only [bs, List.mem_toFinset, List.mem_filter, mem_search _ _ _ di,
    Valid, completions_eq G u seed vs dv hv, beq_iff_eq, HasCount]
  simp [hi, allColors]

def fixedSizes (t : Fin r ↪ Fin n) : List ℕ :=
  (search (G.comap u) (Clique.pins w t) seed is).map (completions G u seed vs)

include clique in
theorem fixed_counts (t : Fin r ↪ Fin n) (dv : vs.Nodup) (hv : ∀ v, v ∈ vs)
    (di : is.Nodup) (hi : ∀ i, i ∈ is) (k : ℕ) :
    multiplicity G u n k = n.descFactorial r * (fixedSizes G u w seed vs is t).count k := by
  classical
  rw [normalize G u w clique t k]
  congr 1
  let bs := search (G.comap u) (Clique.pins w t) seed is
  have nd : bs.Nodup := search_nodup _ _ _ di
  have eq : (fixedSizes G u w seed vs is t).count k =
      (bs.filter fun b => completions G u seed vs b == k).length := by
    change (bs.map _).count k = _
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [eq, Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup (nd.filter _)]
  apply Fintype.card_of_subtype
  intro b
  simp only [bs, List.mem_toFinset, List.mem_filter, mem_search _ _ _ di,
    Valid, completions_eq G u seed vs dv hv, beq_iff_eq, HasCount]
  simp only [hi, not_true_eq_false, false_implies, implies_true, and_true, forall_const,
    SimpleGraph.comap_adj, Clique.pins, and_assoc]
  exact and_congr_left' ⟨fun h i => (h _ i rfl).symm, fun h _ i e => e ▸ (h i).symm⟩

end FourColorTheorem.BoundaryCounts
