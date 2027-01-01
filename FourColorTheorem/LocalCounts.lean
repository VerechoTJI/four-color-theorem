import FourColorTheorem.Counting
import FourColorTheorem.Slots
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# Counting from the ends of edges

Index the SAC cells by independent assignments to the two ends of every
dart. For each assignment, every face can count its compatible choices
using just its own ATG leg. The product of those counts is the number
of global lifts. This works for arbitrary finite layouts with a local
map, even with multiplicities and weights. In a hypermap, each face
contains a dart and hence each lift, if it exists, is unique.
-/

namespace FourColorTheorem
open FourColor TimeBands
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open scoped Classical
noncomputable section

namespace ATG

variable {S X Y : Type} [Fintype S] (L : Layout S X) (M : Layout S Y) (f : Y → X)

/-- The product of local counts, using only one leg at a time. -/
def lifts (x : X) : ℕ :=
  ∏ s, ∑ᶠ y : M.Leg s, delta L f s (x, y.out)

variable [Fintype Y] [Nonempty Y]

theorem lifts_eq (h : M.Local L f) (x : X) :
    lifts L M f x = ∑ y, kernel L f (x,y) := by
  have localTest (s : S) : M.At s (fun y => delta L f s (x,y)) := by
    intro y z hyz
    have a := h s hyz
    have eq : L.rel s x (f y) ↔ L.rel s x (f z) :=
      ⟨fun b => L.trans b a, fun b => L.trans b (L.symm a)⟩
    simp only [delta, eq]
  exact (Layout.sum_factor (L := M) Finset.univ (by simp) _ localTest).symm

theorem lifts_card (h : M.Local L f) (x : X) :
    lifts L M f x = Nat.card {y // x = f y} := by
  rw [lifts_eq L M f h, Nat.card_eq_fintype_card]
  simp only [kernel_eq, Finset.sum_boole, Nat.cast_id, Fintype.card_subtype]

variable [Fintype X] (T : X → ℕ) (F : Level)

/-- Every possible input gets one cell. A rejected input has weight zero. -/
def liftPole : Pole :=
  encode F fun x => ((T x * lifts L M f x : ℕ) : ℝ)

/-- Exchange the order of summation. The two sides index cells by X
and sum the restriction over Y respectively. -/
theorem liftPole_width (h : M.Local L f) (W : Pole →ₗ[ℝ] ℝ)
    (mass : ∀ c : Cell, W c.pole = c.mass) :
    W (liftPole L M f T F) = ((∑ y, contract L f T y : ℕ) : ℝ) := by
  rw [liftPole, width_encode F W mass, ← Nat.cast_sum]
  apply congrArg Nat.cast
  simp only [lifts_eq L M f h, Finset.mul_sum, contract]
  exact Finset.sum_comm

/-- For an injective map, the entry at the specified cell has no
multiplicity. It is the individual entry of the restricted tensor. -/
theorem own_cell (h : M.Local L f) (inj : Function.Injective f) (y : Y) :
    sheet (liftPole L M f T F) (offset F (f y)) = (contract L f T y : ℝ) := by
  rw [liftPole, sample, lifts_eq L M f h, contract_eq]
  simp [kernel_eq, inj.eq_iff]

/-- This statement keeps the site type arbitrary, as in the definition
of the ATG partition function. -/
theorem pole_partition {D C : Type} [Fintype D] [Fintype C] [Nonempty C]
    (src dst : D → S) (W : Pole →ₗ[ℝ] ℝ) (mass : ∀ c : Cell, W c.pole = c.mass) :
    W (liftPole (edgeLayout src dst C) (vertexLayout S C) (copies src dst)
      (edgeTests D C) F) = (partition src dst C : ℝ) :=
  liftPole_width _ _ _ _ F (copies_local _ _) W mass

end ATG

/-- A nonnegative table is visible at a time precisely when its width is
positive. The forward direction uses strict monotonicity on all poles. -/
theorem time_pos_iff_width {I : Type} [Fintype I] (F : Level) (a : I → ℕ)
    (W : Pole →ₗ[ℝ] ℝ) (strict : StrictMono W) :
    (∃ z : Time, 0 < (encode F fun i => (a i : ℝ)).val (.inr z)) ↔
    0 < W (encode F fun i => (a i : ℝ)) := by
  let p := encode F fun i => (a i : ℝ)
  have nonneg : 0 ≤ p := by
    intro z
    change (0 : ℝ) ≤ (encode F fun i => (a i : ℝ)).val z
    by_cases h : ∃ i : I, z ∈ (cellAt F i).set
    · obtain ⟨i,hi⟩ := h
      rw [read_mem F _ hi]
      exact Nat.cast_nonneg _
    · rw [read_outside F _ (not_exists.mp h)]
  constructor
  · rintro ⟨z,hz⟩
    have hp : 0 < p := lt_of_le_not_ge nonneg fun e => hz.not_ge (e (.inr z))
    exact (map_zero W) ▸ strict hp
  · intro hw
    by_contra! zero
    have pin : Pin p := fun z => le_antisymm (zero z) (nonneg (.inr z))
    have off := (pin_encode F _).mp pin
    simp [encode, off] at hw

variable {D : Type} [Fintype D] (G : Hypermap D) (F : Level)

/-- A time cell specifies colors at both ends of each dart. Its weight
counts the face assignments passing all the local compatibility tests. -/
def edgePole : Pole :=
  ATG.liftPole (ATG.edgeLayout (owner G) (owner G ∘ G.edge) Color)
    (ATG.vertexLayout (Face G) Color) (ATG.copies (owner G) (owner G ∘ G.edge))
    (ATG.edgeTests D Color) F

theorem edgePole_width (W : Pole →ₗ[ℝ] ℝ) (mass : ∀ c : Cell, W c.pole = c.mass) :
    W (edgePole G F) = (Z G : ℝ) :=
  ATG.pole_partition F _ _ W mass

/-- At the location determined by a face assignment we can read its
individual test, whether it passes or fails. -/
theorem read_edges (c : Face G → Color) :
    sheet (edgePole G F)
      (offset F (ATG.copies (owner G) (owner G ∘ G.edge) c)) =
      if Proper G c then 1 else 0 := by
  have inj : Function.Injective
      (ATG.copies (C := Color) (owner G) (owner G ∘ G.edge)) := by
    intro a b hab
    funext s
    obtain ⟨d,rfl⟩ := owner_surj G s
    exact congrArg Prod.fst (congrFun hab d)
  rw [edgePole, ATG.own_cell _ _ _ _ F (ATG.copies_local _ _) inj]
  change (ATG.boundary (owner G) (owner G ∘ G.edge) Color c : ℝ) = _
  simp only [ATG.boundary_eq, Function.comp_apply, Proper, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]
  exact congrArg (fun d => @ite ℝ (Proper G c) d 1 0) (Subsingleton.elim _ _)

/-- A coloring supplies a specified point of positive weight. -/
theorem time_of_coloring (h : G.FourColorable) :
    ∃ z : Time, 0 < (edgePole G F).val (.inr z) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨c,hc⟩ := (coloringEquiv G).symm ⟨k,hk⟩
  refine ⟨(offset F (ATG.copies (owner G) (owner G ∘ G.edge) c), 1), ?_⟩
  change 0 < sheet (edgePole G F) _
  simp [read_edges, hc]

theorem edge_time_iff (W : Pole →ₗ[ℝ] ℝ) (mass : ∀ c : Cell, W c.pole = c.mass)
    (strict : StrictMono W) :
    (∃ z : Time, 0 < (edgePole G F).val (.inr z)) ↔ 0 < Z G := by
  unfold edgePole ATG.liftPole
  rw [time_pos_iff_width F _ W strict]
  change 0 < W (edgePole G F) ↔ _
  rw [edgePole_width G F W mass, Nat.cast_pos]

end
end FourColorTheorem
