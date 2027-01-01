import FourColorTheorem.Faces
import FourColorTheorem.Ledger
import FourColor.Discharge

/-!
# Planar charge as a pole on the SAC time axis

We assign a separate unit-mass time cell to each face. On that cell the
pole records the face's final score. Its normalized width is fixed by the
Euler characteristic of the sphere, regardless of how the rules transfer
charge. This gives the positive face needed in the proof.
-/

namespace FourColorTheorem
open FourColor TimeBands
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open scoped Classical
noncomputable section

variable (F : Level) {D : Type} [Fintype D] (G : Hypermap D)

def location (s : Face G) : ℝ :=
  (((Fintype.equivFin (Face G)) s).val : ℝ) * (degree F : ℝ)

def profile : Pole :=
  ledger F Finset.univ (location F G) (owner G) (across G) G.dscore1

/-- For a planar, plain, cubic and connected map the total is 120. -/
theorem total_width (h : G.PlanarPlainCubicConnected) :
    width F (profile F G) = 120 := by
  rw [profile, ledger_width, Finset.card_univ, card_face]
  have euler : 6 * (fcard G.face Set.univ : ℝ) = (Fintype.card D : ℝ) + 12 := by
    exact_mod_cast (G.cubic_euler h.toPlainCubicConnected).mp h.planar
  linarith

theorem profile_not_pin (h : G.PlanarPlainCubicConnected) : ¬ Pin (profile F G) :=
  not_pin_of_width_pos (F := F) (by rw [total_width F G h]; norm_num)

/-- Identify a fiber of the face projection with its orbit and distribute
the cost of ten per incident dart. -/
theorem balance_eq (d : D) :
    balance (owner G) (across G) G.dscore1 (owner G d) = G.dscore d := by
  have fiber : @Finset.filter D (fun y => owner G y = owner G d)
      (fun _ => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (fun y => G.cface d y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (owner_eq G).trans G.cfaceC
  have count : (Finset.univ.filter (fun y => G.cface d y)).card = G.arity d := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  rw [balance, fiber, Finset.sum_sub_distrib, Finset.sum_const, count, nsmul_eq_mul,
    Hypermap.dscore]
  simp only [Hypermap.dscore2, across, Equiv.ofBijective_apply, Nat.cast_mul, Nat.cast_ofNat]
  ring

include F in
/-- The argument applies to any totally imaginary Galois level. -/
theorem positive_face (h : G.PlanarPlainCubicConnected) : ∃ d, 0 < G.dscore d := by
  have pos : 0 < width F (profile F G) := by rw [total_width F G h]; norm_num
  obtain ⟨s,_,hs⟩ := positive_balance F _ _ _ _ _ (fun _ => Finset.mem_univ _) pos
  obtain ⟨d,rfl⟩ := owner_surj G s
  exact ⟨d, (balance_eq G d) ▸ hs⟩

end
end FourColorTheorem
