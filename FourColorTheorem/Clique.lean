import FourColorTheorem.Enumeration
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Fixing the colors of a clique

Use a distinguished ordered clique to remove the symmetry of the color
names. Restricting a proper coloring to that clique gives an injection.
All injections give equally large fibers, by extending a bijection between
the two images to a permutation of the palette.
-/

namespace FourColorTheorem.Clique
open Enumeration
noncomputable section
variable {V : Type} {k n : ℕ} (G : SimpleGraph V) (v : Fin k → V)
  (clique : ∀ i j, i ≠ j → G.Adj (v i) (v j))

def pins (b : Fin k ↪ Fin n) (x : V) (a : Fin n) : Prop :=
  ∀ i, v i = x → b i = a

abbrev Extensions (b : Fin k ↪ Fin n) :=
  {c // Satisfies G (pins v b) c}

def restrict (c : G.Coloring (Fin n)) : Fin k ↪ Fin n where
  toFun i := c (v i)
  inj' := by
    intro i j eq
    by_contra h
    exact c.valid (clique i j h) eq

/-- Recolor every assignment in one fiber to extend a common fixed injection. -/
def fiber (b t : Fin k ↪ Fin n) :
    {c : G.Coloring (Fin n) // restrict G v clique c = b} ≃ Extensions G v t := by
  let ex := Equiv.Perm.exists_extending_pair b t b.injective t.injective
  let σ := Classical.choose ex
  have rename : ∀ i, σ (b i) = t i := Classical.choose_spec ex
  refine {
    toFun := fun c => ⟨fun x => σ (c.1 x), ?_, ?_⟩
    invFun := fun d => ⟨SimpleGraph.Coloring.mk (fun x => σ.symm (d.1 x))
        (fun {x y} h => σ.symm.injective.ne (d.2.2 x y h)), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x i eq
    subst x
    have h : c.1 (v i) = b i := congrArg (fun a : Fin k ↪ Fin n => a i) c.2
    exact (rename i).symm.trans (congrArg σ h.symm)
  · exact fun _ _ h => σ.injective.ne (c.1.valid h)
  · apply Function.Embedding.ext
    intro i
    change σ.symm (d.1 (v i)) = b i
    rw [← d.2.1 _ i rfl, ← rename i, σ.symm_apply_apply]
  · intro c
    apply Subtype.ext
    ext x : 1
    exact σ.symm_apply_apply (c.1 x)
  · intro d
    apply Subtype.ext
    funext x
    exact σ.apply_symm_apply (d.1 x)

def split (t : Fin k ↪ Fin n) :
    G.Coloring (Fin n) ≃ (Fin k ↪ Fin n) × Extensions G v t :=
  (Equiv.sigmaFiberEquiv (restrict G v clique)).symm.trans
    ((Equiv.sigmaCongrRight fun b => fiber G v clique b t).trans (Equiv.sigmaEquivProd _ _))

include clique in
theorem factor [Fintype V] (t : Fin k ↪ Fin n) :
    graphPartition G n = n.descFactorial k * Nat.card (Extensions G v t) := by
  classical
  rw [graph_partition_count, Nat.card_congr (split G v clique t), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin k ↪ Fin n), Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]

instance [DecidableEq V] (b : Fin k ↪ Fin n) (x : V) (a : Fin n) :
    Decidable (pins v b x a) := by unfold pins; infer_instance

include clique in
theorem compute [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (t : Fin k ↪ Fin n)
    (base : Fin n) {xs : List V} (distinct : xs.Nodup) (cover : ∀ x, x ∈ xs) :
    graphPartition G n = n.descFactorial k * (search G (pins v t) base xs).length := by
  rw [factor G v clique t, Extensions, Enumeration.count G (pins v t) base distinct cover]

end
end FourColorTheorem.Clique
