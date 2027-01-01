import FourColorTheorem.ATGGlue
import FourColorTheorem.JointColoring

/-!
# Counting across a graph separation

Two induced subgraphs cover the vertices and edges. Their intersection,
indexed by I, need not be a clique. For each boundary coloring b, the
number of global colorings extending b is the product of the two extension
counts. Summing gives the ATG contraction. On SAC time cells the product
is pointwise, and the sum is a single width measurement.
-/

namespace FourColorTheorem
open TimeBands
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open scoped Classical
noncomputable section

variable {V A B I : Type} (G : SimpleGraph V)

/-- A separation specified by injective maps, so the pieces may have
different vertex types. The intersection is enumerated by a common index. -/
structure Separation (A B I : Type) where
  left : A ↪ V
  right : B ↪ V
  l : I → A
  r : I → B
  shared : ∀ i, left (l i) = right (r i)
  overlap : ∀ a b, left a = right b → ∃ i, l i = a ∧ r i = b
  vertices : ∀ v, (∃ a, left a = v) ∨ (∃ b, right b = v)
  edges : ∀ x y, G.Adj x y →
    (∃ a a', left a = x ∧ left a' = y) ∨ (∃ b b', right b = x ∧ right b' = y)

namespace Separation

variable {G} (s : Separation G A B I) {n : ℕ}

def boundary (i : I) : V := s.left (s.l i)

abbrev Fiber (H : SimpleGraph V) (u : I → V) (b : I → Fin n) :=
  {c : H.Coloring (Fin n) // ∀ i, c (u i) = b i}

def ways (H : SimpleGraph V) (u : I → V) (b : I → Fin n) : ℕ :=
  Nat.card (Fiber H u b)

def restrict (b : I → Fin n) :
    Fiber G s.boundary b →
      Fiber (G.comap s.left) s.l b × Fiber (G.comap s.right) s.r b := fun c =>
  (⟨SimpleGraph.Coloring.mk (c.1 ∘ s.left) (fun e => c.1.valid e), c.2⟩,
   ⟨SimpleGraph.Coloring.mk (c.1 ∘ s.right) (fun e => c.1.valid e), fun i =>
       (congrArg c.1 (s.shared i).symm).trans (c.2 i)⟩)

theorem unique (b : I → Fin n) : Function.Injective (s.restrict b) := by
  intro c d same
  apply Subtype.ext
  ext v : 1
  rcases s.vertices v with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact congrArg (fun z => z.1.1 x) same
  · exact congrArg (fun z => z.2.1 x) same

/-- Glue two witnesses by an ATG product of site-local factors. -/
theorem join [Finite V] (seed : Fin n) (b : I → Fin n) :
    Function.Surjective (s.restrict b) := by
  rintro ⟨a,d⟩
  have agree (x y) (eq : s.left x = s.right y) : a.1 x = d.1 y := by
    obtain ⟨i,rfl,rfl⟩ := s.overlap x y eq
    exact (a.2 i).trans (d.2 i).symm
  obtain ⟨c,hr,hl⟩ := ATG.amalgamate seed s.left.injective s.right.injective a.1 d.1 agree
  have valid : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y := by
    intro x y e
    rcases s.edges x y e with ⟨u,v,rfl,rfl⟩ | ⟨u,v,rfl,rfl⟩
    · rw [hl, hl]
      exact a.1.valid (show (G.comap s.left).Adj u v from e)
    · rw [hr, hr]
      exact d.1.valid (show (G.comap s.right).Adj u v from e)
  refine ⟨⟨SimpleGraph.Coloring.mk c (fun e => valid e), fun i =>
      (hl (s.l i)).trans (a.2 i)⟩, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    ext i : 1
    exact hl i
  · apply Subtype.ext
    ext i : 1
    exact hr i

theorem product [Finite V] (seed : Fin n) (b : I → Fin n) :
    ways G s.boundary b =
      ways (G.comap s.left) s.l b * ways (G.comap s.right) s.r b := by
  exact (Nat.card_congr (Equiv.ofBijective (s.restrict b) ⟨s.unique b,s.join seed b⟩)).trans
    (Nat.card_prod _ _)

variable [Fintype V] [Fintype I]

theorem sum_ways (u : I → V) (m : ℕ) :
    graphPartition G m = ∑ b : I → Fin m, ways G u b := by
  let read : G.Coloring (Fin m) → I → Fin m := fun c i => c (u i)
  have fiber (b : I → Fin m) : {c // read c = b} ≃ Fiber G u b :=
    Equiv.subtypeEquivRight fun _ => funext_iff
  rw [graph_partition_count, ← Nat.card_congr (Equiv.sigmaFiberEquiv read), Nat.card_sigma]
  exact Finset.sum_congr rfl fun b _ => Nat.card_congr (fiber b)

include s in
theorem contract (seed : Fin n) :
    graphPartition G n =
      ∑ b : I → Fin n, ways (G.comap s.left) s.l b * ways (G.comap s.right) s.r b := by
  rw [sum_ways s.boundary]
  exact Finset.sum_congr rfl fun b _ => s.product seed b

variable (F : Level)

/-- Each time cell is indexed by a boundary coloring, even if it has
no extension on either piece. -/
def piece (H : SimpleGraph V) (u : I → V) (m : ℕ) : Pole :=
  encode F (fun b : I → Fin m => (ways H u b : ℝ))

def coupled (m : ℕ) : Pole :=
  encode F (fun b : I → Fin m =>
    (ways (G.comap s.left) s.l b : ℝ) * (ways (G.comap s.right) s.r b : ℝ))

omit [Fintype V] in
theorem pointwise (m : ℕ) (z : Label) :
    (s.coupled F m).val z =
      (piece F (G.comap s.left) s.l m).val z * (piece F (G.comap s.right) s.r m).val z :=
  encode_mul F (fun b => (ways (G.comap s.left) s.l (n := m) b : ℝ))
    (fun b => (ways (G.comap s.right) s.r b : ℝ)) z

theorem read_width (seed : Fin n) (W : Pole →ₗ[ℝ] ℝ) (mass : ∀ c : Cell, W c.pole = c.mass) :
    W (s.coupled F n) = (graphPartition G n : ℝ) := by
  rw [coupled, width_encode F W mass, s.contract seed]
  simp only [Nat.cast_sum, Nat.cast_mul]

end Separation
end
end FourColorTheorem
