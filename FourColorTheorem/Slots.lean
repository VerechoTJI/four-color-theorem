import FourColorTheorem.TimeBands

/-!
# A faithful representation of finite functions by SAC time cells

The bands all use the same level and Galois label. Each has mass one
and two distinct indices have disjoint supports. Pointwise products
of tables therefore become pointwise products on the entire label
space. The SAC width of a table is its sum.
-/

namespace FourColorTheorem.TimeBands
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open scoped Classical
noncomputable section

variable (F : Level) {I : Type*} [Fintype I]

def offset (i : I) : ℝ := ((Fintype.equivFin I i).val : ℝ) * degree F
def cellAt (i : I) : Cell := unitCell F (offset F i)

theorem offsets_separate {i j : I} (ne : i ≠ j) :
    offset F i + degree F ≤ offset F j ∨ offset F j + degree F ≤ offset F i := by
  let e := Fintype.equivFin I
  have step {x y : I} (h : (e x).val < (e y).val) :
      offset F x + degree F ≤ offset F y := by
    have k : ((e x).val : ℝ) + 1 ≤ (e y).val := by exact_mod_cast Nat.succ_le_of_lt h
    have m := mul_le_mul_of_nonneg_right k (degree_pos F).le
    rw [add_mul, one_mul] at m
    exact m
  have h : (e i).val ≠ (e j).val := fun a => ne (e.injective (Fin.ext a))
  exact (lt_or_gt_of_ne h).imp step step

theorem start_mem (i : I) : Sum.inr (offset F i, 1) ∈ (cellAt F i).set :=
  ⟨(offset F i, 1), ⟨⟨le_rfl, lt_add_of_pos_right (offset F i) (degree_pos F)⟩, rfl⟩, rfl⟩

theorem slots_disjoint {i j : I} (ne : i ≠ j) :
    Disjoint (cellAt F i).set (cellAt F j).set := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,⟨hi,_⟩,rfl⟩ ⟨w,⟨hj,_⟩,eq⟩
  have e : w = z := Sum.inr.inj eq
  subst w
  rcases offsets_separate F ne with h | h
  · exact (not_lt.mpr h) (hj.1.trans_lt hi.2)
  · exact (not_lt.mpr h) (hi.1.trans_lt hj.2)

def encode (w : I → ℝ) : Pole := ∑ i, w i • (cellAt F i).pole

theorem read_mem (w : I → ℝ) {i : I} {z : Label} (hz : z ∈ (cellAt F i).set) :
    (encode F w).val z = w i := by
  simp only [encode, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp [Cell.pole, hz]
  · intro j _ ne
    have off : z ∉ (cellAt F j).set :=
      fun hj => Set.disjoint_left.mp (slots_disjoint F ne) hj hz
    simp [Cell.pole, off]
  · simp

theorem read_outside (w : I → ℝ) {z : Label} (hz : ∀ i : I, z ∉ (cellAt F i).set) :
    (encode F w).val z = 0 := by
  simp [encode, Finset.sum_apply, Cell.pole, hz]

theorem sample (w : I → ℝ) (i : I) :
    sheet (encode F w) (offset F i) = w i :=
  read_mem F w (start_mem F i)

theorem encode_injective : Function.Injective (encode F (I := I)) := by
  intro w v h
  funext i
  rw [← sample F w i, h, sample]

/-- On these poles, agreement at the identity label of each cell
determines agreement at every label. -/
theorem pin_encode (w : I → ℝ) : Pin (encode F w) ↔ ∀ i, w i = 0 := by
  constructor
  · intro h i
    rw [← sample F w i]
    exact h (offset F i, 1)
  · intro h z
    simp [encode, h]

theorem encode_mul (v w : I → ℝ) (z : Label) :
    (encode F (v * w)).val z = (encode F v).val z * (encode F w).val z := by
  by_cases h : ∃ i : I, z ∈ (cellAt F i).set
  · obtain ⟨i,hi⟩ := h
    rw [read_mem F _ hi, read_mem F _ hi, read_mem F _ hi]
    rfl
  · have hz := not_exists.mp h
    rw [read_outside F _ hz, read_outside F _ hz, zero_mul]

theorem width_encode (W : Pole →ₗ[ℝ] ℝ) (mass : ∀ c : Cell, W c.pole = c.mass)
    (w : I → ℝ) : W (encode F w) = ∑ i, w i := by
  simp only [encode, map_sum, map_smul, mass, cellAt, unit_mass, smul_eq_mul, mul_one]

end
end FourColorTheorem.TimeBands
