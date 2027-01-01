import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Poles
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# A concrete SAC level and an integral on its time cells

We only need the sheet over the identity, so no extension of the width
functional to all places or hypothesis about Riemann–Roch is required.
-/

namespace FourColorTheorem.TimeBands
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open IntermediateField MeasureTheory
noncomputable section

/-- A finite normal field containing a square root of -1 has no real place. -/
theorem hasLevel : Nonempty Level := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (by decide : 0 < 2)
  let K := IntermediateField.adjoin ℚ ({i} : Set Qbar)
  let : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  let F := IntermediateField.normalClosure ℚ K Qbar
  let : FiniteDimensional ℚ F := normalClosure.is_finiteDimensional ℚ K Qbar
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : IsGalois ℚ F := IsGalois.normalClosure ℚ K Qbar
  refine ⟨⟨F, ?_⟩⟩
  have hiK : i ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton i)
  let j : F := ⟨i, IntermediateField.le_normalClosure K hiK⟩
  have hj : j ^ 2 = -1 := by
    apply Subtype.ext
    exact hi
  constructor
  intro f
  have h := congrArg f hj
  rw [map_pow, map_neg, map_one] at h
  linarith [sq_nonneg (f j)]

def level : Level := Classical.choice hasLevel

def sheet (A : Pole) (t : ℝ) : ℝ := A.val (.inr (t, 1))

def band (F : Level) (a b : ℝ) (h : a < b) : Cell := .time ⟨F,F.res 1,a,b,h⟩

theorem sheet_band (F : Level) (a b : ℝ) (h : a < b) :
    sheet (band F a b h).pole = (Set.Ico a b).indicator (1 : ℝ → ℝ) := by
  funext t
  simp [sheet, band, Cell.pole, Cell.set, Band.set, Set.indicator]

/-- Normalized width along the identity sheet. We use it only on finite
linear combinations of time cells over F on that sheet. -/
def width (F : Level) (A : Pole) : ℝ := (∫ t, sheet A t) / (degree F : ℝ)

theorem integrable_band (F : Level) (a b : ℝ) (h : a < b) :
    Integrable (sheet (band F a b h).pole) := by
  rw [sheet_band, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem width_band (F : Level) (a b : ℝ) (h : a < b) :
    width F (band F a b h).pole = (band F a b h).mass := by
  rw [width, sheet_band, integral_indicator measurableSet_Ico]
  change (∫ _ in Set.Ico a b, (1 : ℝ)) / _ = _
  rw [setIntegral_const, Real.volume_real_Ico_of_le h.le, smul_eq_mul, mul_one]
  rfl

theorem degree_pos (F : Level) : 0 < (degree F : ℝ) := by
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))

/-- Translation does not change the unit of charge. Its ordinary length
is the field degree, so its normalized SAC mass is exactly one. -/
def unitCell (F : Level) (a : ℝ) : Cell :=
  band F a (a + degree F) (lt_add_of_pos_right _ (degree_pos F))

theorem unit_mass (F : Level) (a : ℝ) : (unitCell F a).mass = 1 := by
  change (a + (degree F : ℝ) - a) / (degree F : ℝ) = 1
  rw [add_sub_cancel_left, div_self (degree_pos F).ne']

theorem unit_nonneg (F : Level) (a t : ℝ) : 0 ≤ sheet (unitCell F a).pole t := by
  rw [unitCell, sheet_band]
  simp only [Set.indicator, Pi.one_apply]
  split <;> simp

theorem width_pos_iff (F : Level) (A : Pole) :
    0 < width F A ↔ 0 < ∫ t, sheet A t := by
  rw [width, lt_div_iff₀ (degree_pos F), zero_mul]

theorem not_pin_of_width_pos {F : Level} {A : Pole} (h : 0 < width F A) : ¬ Pin A := by
  intro hp
  have hz : sheet A = 0 := funext fun t => hp (t, 1)
  rw [width, hz] at h
  simp at h

/-- A credit on a unit time cell. -/
def post (F : Level) (a : ℝ) (q : ℤ) : Pole :=
  (q : ℝ) • (unitCell F a).pole

theorem sheet_post (F : Level) (a : ℝ) (q : ℤ) (t : ℝ) :
    sheet (post F a q) t = (q : ℝ) * sheet (unitCell F a).pole t := rfl

theorem integrable_post (F : Level) (a : ℝ) (q : ℤ) :
    Integrable (sheet (post F a q)) :=
  (integrable_band F a _ (lt_add_of_pos_right _ (degree_pos F))).const_mul (q : ℝ)

theorem width_post (F : Level) (a : ℝ) (q : ℤ) : width F (post F a q) = q := by
  have h : width F (unitCell F a).pole = 1 := by
    rw [← unit_mass F a, unitCell, width_band]
  unfold width at *
  simp_rw [sheet_post]
  rw [integral_const_mul, mul_div_assoc, h, mul_one]

variable {I : Type*}

theorem sheet_sum (s : Finset I) (p : I → Pole) (t : ℝ) :
    sheet (∑ i ∈ s, p i) t = ∑ i ∈ s, sheet (p i) t := by
  simp only [sheet, Submodule.coe_sum, Finset.sum_apply]

theorem width_sum (F : Level) (s : Finset I) (p : I → Pole)
    (h : ∀ i ∈ s, Integrable (sheet (p i))) :
    width F (∑ i ∈ s, p i) = ∑ i ∈ s, width F (p i) := by
  simp only [width, sheet_sum]
  rw [integral_finsetSum s h, Finset.sum_div]

theorem positive_entry (F : Level) (s : Finset I) (a : I → ℝ) (q : I → ℤ)
    (h : 0 < width F (∑ i ∈ s, post F (a i) (q i))) : ∃ i ∈ s, 0 < q i := by
  by_contra! all
  apply (not_le.mpr ((width_pos_iff F _).mp h))
  apply integral_nonpos
  intro t
  rw [sheet_sum]
  apply Finset.sum_nonpos
  intro i hi
  rw [sheet_post]
  have neg : (q i : ℝ) ≤ 0 := Int.cast_nonpos.mpr (all i hi)
  exact mul_nonpos_of_nonpos_of_nonneg neg (unit_nonneg F _ _)

end
end FourColorTheorem.TimeBands
