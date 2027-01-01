import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The coordinate algebra of a finite set of solutions

Over a field of q elements we include the relations Xᵢ^q = Xᵢ.
The indicator polynomials give a partition of unity. Multiplication by
a polynomial acts on each piece by its value at the corresponding point.
Adding equations kills precisely the pieces where an equation fails.
In particular the dimension counts solutions with no multiplicities.
-/

namespace FourColorTheorem.FinitePoints
open MvPolynomial
open scoped Classical
noncomputable section

variable {V K : Type} [Field K] [Fintype K] (S : Set (MvPolynomial V K))

/-- The solutions in the given field. -/
abbrev Points := {c : V → K // ∀ p ∈ S, eval c p = 0}

/-- Include one field equation per variable, as well as the supplied equations. -/
def relations : Ideal (MvPolynomial V K) :=
  Ideal.span (Set.range (fun v : V => (X v : MvPolynomial V K) ^ Fintype.card K - X v) ∪ S)

def evaluate : MvPolynomial V K →ₐ[K] (Points S → K) :=
  AlgHom.pi fun c : Points S => aeval c.1

omit [Fintype K] in
theorem evaluate_apply (p : MvPolynomial V K) (c : Points S) :
    evaluate S p c = eval c.1 p := rfl

theorem relations_le : relations S ≤ RingHom.ker (evaluate S) := by
  apply Ideal.span_le.mpr
  intro p hp
  apply RingHom.mem_ker.mpr
  funext c
  rw [evaluate_apply, Pi.zero_apply]
  rcases hp with ⟨v,rfl⟩ | hp
  · simp only [map_sub, map_pow, eval_X, FiniteField.pow_card, sub_self]
  · exact c.2 p hp

variable [Fintype V]

theorem indicator_sum : ∑ c : V → K, indicator c = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero
  · intro c
    rw [map_sub, map_one, map_sum, Finset.sum_eq_single c]
    · rw [eval_indicator_apply_eq_one, sub_self]
    · exact fun b _ h => eval_indicator_apply_eq_zero c b h.symm
    · exact fun h => (h (Finset.mem_univ c)).elim
  · apply Submodule.sub_mem
    · exact Submodule.sum_mem _ fun c _ => indicator_mem_restrictDegree c
    · simp [mem_restrictDegree_iff_sup]

omit [Fintype V] in
private theorem gate (v : V) (a : K) :
    (X v - C a) * (1 - (X v - C a) ^ (Fintype.card K - 1)) =
      -((X v : MvPolynomial V K) ^ Fintype.card K - X v) := by
  have frob : (X v - C a) ^ Fintype.card K =
      (X v : MvPolynomial V K) ^ Fintype.card K - C a := by
    obtain ⟨p, hc, n, hp, hn⟩ := FiniteField.card' K
    let : Fact p.Prime := ⟨hp⟩
    rw [hn, sub_pow_char_pow (p := p), ← map_pow, ← hn, FiniteField.pow_card]
  rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (Fintype.one_lt_card.le), frob]
  abel

local notation "π" => Ideal.Quotient.mk (relations S)

/-- The indicator is an eigenvector for multiplication by any coordinate. -/
theorem mul_indicator_X (v : V) (c : V → K) :
    π (X v) * π (indicator c) = π (C (c v)) * π (indicator c) := by
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem
    (fun i : V => 1 - ((X i : MvPolynomial V K) - C (c i)) ^ (Fintype.card K - 1))
    (Finset.mem_univ v)
  have zero : π ((X v : MvPolynomial V K) ^ Fintype.card K - X v) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (.inl ⟨v, rfl⟩))
  apply sub_eq_zero.mp
  rw [← sub_mul, ← map_sub, ← map_mul, indicator, hr, ← mul_assoc, gate,
    map_mul, map_neg, zero, neg_zero, zero_mul]

theorem mul_indicator (p : MvPolynomial V K) (c : V → K) :
    π p * π (indicator c) = π (C (eval c p)) * π (indicator c) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval_C]
  | add p r hp hr => rw [map_add, add_mul, hp, hr, map_add, map_add, map_add, add_mul]
  | mul_X p v ih =>
    rw [map_mul, mul_assoc, mul_indicator_X, mul_left_comm, ih, map_mul, eval_X,
        map_mul, map_mul]
    ac_rfl

theorem killed (c : V → K) (p : MvPolynomial V K) (hp : p ∈ S) (bad : eval c p ≠ 0) :
    π (indicator c) = 0 := by
  have unit : IsUnit (π (C (eval c p))) := ((isUnit_iff_ne_zero.mpr bad).map C).map π
  have zero : π p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (.inr hp))
  rw [← unit.mul_right_eq_zero, ← mul_indicator, zero, zero_mul]

/-- The field and input equations generate the full vanishing ideal. -/
theorem relations_eq_ker : relations S = RingHom.ker (evaluate S) := by
  refine le_antisymm (relations_le S) ?_
  intro p hp
  have eq := RingHom.mem_ker.mp hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  calc
    π p = π p * π (∑ c : V → K, indicator c) := by rw [indicator_sum, map_one, mul_one]
    _ = 0 := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro c _
      by_cases good : ∀ q ∈ S, eval c q = 0
      · have at_c : eval c p = 0 := congrFun eq (⟨c,good⟩ : Points S)
        rw [mul_indicator, at_c, map_zero, map_zero, zero_mul]
      · push Not at good
        obtain ⟨q,hq,fail⟩ := good
        rw [killed S c q hq fail, mul_zero]

theorem onto : Function.Surjective (evaluate S) := by
  intro f
  refine ⟨∑ c : Points S, C (f c) * indicator c.1, ?_⟩
  funext d
  rw [evaluate_apply, map_sum, Finset.sum_eq_single d]
  · rw [map_mul, eval_C, eval_indicator_apply_eq_one, mul_one]
  · intro c _ ne
    rw [map_mul, eval_indicator_apply_eq_zero d.1 c.1 (fun h => ne (Subtype.ext h.symm)),
      mul_zero]
  · exact fun h => (h (Finset.mem_univ d)).elim

/-- Restriction of polynomials to the solution set is an algebra isomorphism. -/
def coordinates : (MvPolynomial V K ⧸ relations S) ≃ₐ[K] (Points S → K) :=
  (Ideal.quotientEquivAlgOfEq K (relations_eq_ker S)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (onto S))

theorem dimension :
    Module.finrank K (MvPolynomial V K ⧸ relations S) = Nat.card (Points S) := by
  rw [(coordinates S).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end
end FourColorTheorem.FinitePoints
