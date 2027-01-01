import FourColorTheorem.Counting
import FourColorTheorem.Slots

/-!
# Common colorings via ATG tests and SAC time cells

Every assignment has a distinct cell, including assignments that fail
an edge test. The value on it is the corresponding ATG contraction.
Adding an edge set to a graph multiplies the two functions on labels.
An overlap on the time axis is therefore a simultaneous proper coloring.
The number of colors here is arbitrary.
-/

namespace FourColorTheorem
open TimeBands
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (F : Level) (G H : SimpleGraph V) (n : ℕ)

def accepts (c : V → Fin n) : Prop := ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

def tests (c : V → Fin n) : ℝ :=
  (ATG.boundary (fun d : Arc G => d.val.1) (fun d => d.val.2) (Fin n) c : ℕ)

theorem tests_eq (c : V → Fin n) :
    tests G n c = if accepts G n c then 1 else 0 := by
  have h : (∀ d : Arc G, c d.val.1 ≠ c d.val.2) ↔ accepts G n c :=
    ⟨fun a u v e => a ⟨(u,v),e⟩, fun a d => a d.2⟩
  simp only [tests, ATG.boundary_eq, h, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

theorem tests_sup : tests (G ⊔ H) n = tests G n * tests H n := by
  funext c
  have h : accepts (G ⊔ H) n c ↔ accepts G n c ∧ accepts H n c := by
    constructor
    · intro a
      exact ⟨fun _ _ e => a (.inl e), fun _ _ e => a (.inr e)⟩
    · rintro ⟨g,h⟩ _ _ (e|e)
      · exact g e
      · exact h e
  rw [Pi.mul_apply, tests_eq, tests_eq, tests_eq]
  by_cases a : accepts G n c <;> simp [h, a]

def coloringPole : Pole := encode F (tests G n)

/-- Evaluation at a chosen time recovers the test for that assignment. -/
theorem read_coloring (c : V → Fin n) :
    sheet (coloringPole F G n) (offset F c) = if accepts G n c then 1 else 0 := by
  rw [coloringPole, sample, tests_eq]

/-- Both orientations of an edge use the same variable assignment. -/
theorem coloringPole_sup (z : Label) :
    (coloringPole F (G ⊔ H) n).val z =
      (coloringPole F G n).val z * (coloringPole F H n).val z := by
  simp only [coloringPole, tests_sup, encode_mul]

theorem sum_coloring (W : Pole →ₗ[ℝ] ℝ) (mass : ∀ c : Cell, W c.pole = c.mass) :
    W (coloringPole F G n) = (graphPartition G n : ℝ) := by
  rw [coloringPole, width_encode F W mass]
  simp only [tests, graphPartition, ATG.partition, Nat.cast_sum]

theorem coloringPole_iff :
    G.Colorable n ↔ ¬ Pin (coloringPole F G n) := by
  rw [coloringPole, pin_encode]
  constructor
  · rintro ⟨c⟩ zero
    have ok : accepts G n c := fun _ _ e => c.valid e
    have impossible := zero c
    simp [tests_eq, ok] at impossible
  · intro h
    obtain ⟨c,hc⟩ := not_forall.mp h
    have ok : accepts G n c := by
      by_contra bad
      exact hc (by simp [tests_eq, bad])
    exact ⟨SimpleGraph.Coloring.mk c fun e => ok e⟩

/-- Exact criterion for two edge sets to admit a common assignment.
It is essential that the two tests be evaluated at the same time. -/
theorem overlap_iff :
    (G ⊔ H).Colorable n ↔ ∃ z : Time,
      (coloringPole F G n).val (.inr z) * (coloringPole F H n).val (.inr z) ≠ 0 := by
  rw [coloringPole_iff F, Pin, not_forall]
  simp only [coloringPole_sup]

end
end FourColorTheorem
