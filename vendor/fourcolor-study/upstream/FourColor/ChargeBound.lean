/-
Copyright (c) 2026. Lean 4 port of the Coq/Rocq formal proof of the Four Color Theorem
by Georges Gonthier (math-comp/fourcolor).
Original Coq development: (c) 2006-2018 Microsoft Corporation and Inria, CeCILL-B.
-/
import FourColor.Present.Basic

/-!
Adapted locally from FourColor/Unavoidability.lean. Only the bounds
on a single transfer are retained. The global total and the positive
face will follow from the SAC time cells in FourColorTheorem.
-/

namespace FourColor

universe u

/-! ### The charge bound for hub sizes 5 to 8 (kernel evaluation) -/

/-- Coq (by conversion in `unavoidability`): the charge bound for hub size 5. -/
theorem check_dbound1_five : checkDbound1 theRedpart (theDruleFork 5) (pcons_ 5) 5 = true := by
  decide +kernel

/-- Coq (by conversion in `unavoidability`): the charge bound for hub size 6. -/
theorem check_dbound1_six : checkDbound1 theRedpart (theDruleFork 6) (pcons_ 6) 5 = true := by
  decide +kernel

/-- Coq (by conversion in `unavoidability`): the charge bound for hub size 7. -/
theorem check_dbound1_seven : checkDbound1 theRedpart (theDruleFork 7) (pcons_ 7) 5 = true := by
  decide +kernel

/-- Coq (by conversion in `unavoidability`): the charge bound for hub size 8. -/
theorem check_dbound1_eight : checkDbound1 theRedpart (theDruleFork 8) (pcons_ 8) 5 = true := by
  decide +kernel

/-- The charge bound for the hub sizes of the range `5 … 8`. -/
theorem check_dbound1_range {n : ℕ} (hn : memRange .pr58 n = true) :
    checkDbound1 theRedpart (theDruleFork n) (pcons_ n) 5 = true := by
  have h : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by
    simp only [memRange, Bool.or_eq_true, beq_iff_eq] at hn
    omega
  rcases h with rfl | rfl | rfl | rfl
  · exact check_dbound1_five
  · exact check_dbound1_six
  · exact check_dbound1_seven
  · exact check_dbound1_eight

/-! ### Transfer from a single face -/

/-- Every dart of a minimal counter-example receives at most five units of charge from the face
of its `face ∘ face` predecessor (the bound `ub_m` of `dscore_cap1` in Coq's proof). -/
theorem dscore1_le_five (red_check : Reducibility) {D : Type u} [Fintype D]
    {G : Hypermap D} (cexG : G.MinimalCounterExample) (y : D) : G.dscore1 y ≤ 5 := by
  classical
  have pcp := Hypermap.minimal_counter_example_is_plain_cubic_pentagonal cexG
  -- `y = face (face x)` for `x = face⁻² y`
  have hy : G.face (G.face (G.invFace2 y)) = y := by
    simp only [Hypermap.invFace2, G.nodeK]
  rw [← hy]
  set x := G.invFace2 y
  set n := G.arity x
  rw [G.dbound1_eq (theDruleFork n) rfl]
  by_cases Dn : memRange .pr58 n = true
  · have fit_x : G.exactFitp x (pcons_ n) = true := G.exact_fitp_pcons_ pcp.pentagonal x
    have := G.check_dbound1P (no_fit_the_redpart red_check cexG) (rfl : G.arity x = n) fit_x
      (check_dbound1_range Dn)
    exact_mod_cast this
  · rw [Hypermap.source_drules_range (theDruleFork n) Dn]
    simp [Hypermap.dbound1]

end FourColor
