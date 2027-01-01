import FourColorTheorem.CliqueSum

/-!
# Two triangles sharing an edge

The running example in Guide.md. The two tips do not meet. Fixing
the colors of the common edge leaves exactly four extensions, two
choices at each tip. The width of the coupled pole is 48.
-/

namespace FourColorTheorem
open FourColorStudy Grid
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

/-- A coloring of a clique is precisely an injection into the palette. -/
theorem complete_palette_count (k n : ℕ) :
    graphPartition (⊤ : SimpleGraph (Fin k)) n = n.descFactorial k := by
  classical
  let e : (⊤ : SimpleGraph (Fin k)).Coloring (Fin n) ≃ (Fin k ↪ Fin n) := {
    toFun := fun c => ⟨c, fun x y eq => by
      by_contra ne
      exact c.valid (show (⊤ : SimpleGraph (Fin k)).Adj x y from ne) eq⟩
    invFun := fun b => SimpleGraph.Coloring.mk b (fun h => b.injective.ne h)
    left_inv := by intro c; ext x : 1; rfl
    right_inv := by intro b; ext x : 1; rfl }
  rw [graph_partition_count, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

namespace Diamond

def edge (x y : Fin 4) : Prop :=
  x ≠ y ∧ ¬ (x = 0 ∧ y = 3 ∨ x = 3 ∧ y = 0)

instance (x y : Fin 4) : Decidable (edge x y) := by unfold edge; infer_instance

def graph : SimpleGraph (Fin 4) where
  Adj := edge
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance (x y : Fin 4) : Decidable (graph.Adj x y) := inferInstanceAs (Decidable (edge x y))

def positions : Fin 4 → Grid.Point := ![(0,3), (4,0), (4,6), (8,3)]

theorem planar : IsPlaneEmbeddable graph := by
  have h : ∀ x y, positions x = positions y → x = y := by decide +kernel
  exact drawable (p := positions) ⟨fun {_ _} => h _ _, by decide +kernel, by decide +kernel⟩

def sides : Separation graph (Fin 3) (Fin 3) (Fin 2) where
  left := Fin.castSuccEmb
  right := Fin.succEmb 3
  l := Fin.succ
  r := Fin.castSucc
  shared := by decide +kernel
  overlap := by decide +kernel
  vertices := by decide +kernel
  edges := by decide +kernel

theorem shared_edge : ∀ i j, i ≠ j → graph.Adj (sides.boundary i) (sides.boundary j) :=
  by decide +kernel

theorem left_triangle : graph.comap sides.left = ⊤ := by
  apply SimpleGraph.ext
  have h : ∀ x y : Fin 3, graph.Adj x.castSucc y.castSucc ↔ x ≠ y := by decide +kernel
  exact funext fun x => funext fun y => propext (h x y)

theorem right_triangle : graph.comap sides.right = ⊤ := by
  apply SimpleGraph.ext
  have h : ∀ x y : Fin 3, graph.Adj x.succ y.succ ↔ x ≠ y := by decide +kernel
  exact funext fun x => funext fun y => propext (h x y)

theorem count : graphPartition graph 4 = 48 := by
  let t : Fin 2 ↪ Fin 4 := Fin.castSuccEmb.trans Fin.castSuccEmb
  have h := sides.clique_sum (0 : Fin 4) t shared_edge
  rw [left_triangle, right_triangle, complete_palette_count,
    show (4 : ℕ).descFactorial 2 = 12 by decide,
    show (4 : ℕ).descFactorial 3 = 24 by decide] at h
  omega

theorem extensions (t : Fin 2 ↪ Fin 4) : Separation.ways graph sides.boundary t = 4 := by
  have h := Separation.factor graph sides.boundary shared_edge t
  rw [count, show (4 : ℕ).descFactorial 2 = 12 by decide] at h
  omega

theorem width (F : Level) (W : Pole →ₗ[ℝ] ℝ) (mass : ∀ c : Cell, W c.pole = c.mass) :
    W (sides.coupled F 4) = 48 := by
  rw [sides.read_width F (0 : Fin 4) W mass, count]
  norm_num

end Diamond
end FourColorTheorem
