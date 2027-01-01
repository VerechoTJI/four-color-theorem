import FourColorTheorem.TimeBands

/-!
# Charge transport on time cells

A node has a band of mass one. Each incidence belongs to one node and
meets a partner under a permutation. Moving a credit from the owner's band
to the partner's band changes the pole, but preserves normalized width.
This construction does not require planar geometry.
-/

namespace FourColorTheorem.TimeBands
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open MeasureTheory
open scoped Classical
noncomputable section

theorem post_add (F : Level) (a : ℝ) (q r : ℤ) :
    post F a (q + r) = post F a q + post F a r := by
  simp only [post, Int.cast_add, add_smul]

theorem post_sum (F : Level) (a : ℝ) {I : Type*} (s : Finset I) (q : I → ℤ) :
    post F a (∑ i ∈ s, q i) = ∑ i ∈ s, post F a (q i) := by
  simp only [post, Int.cast_sum, Finset.sum_smul]

theorem width_add (F : Level) {P Q : Pole}
    (hP : Integrable (sheet P)) (hQ : Integrable (sheet Q)) :
    width F (P + Q) = width F P + width F Q := by
  have h : sheet (P + Q) = fun t => sheet P t + sheet Q t := rfl
  rw [width, h, integral_add hP hQ, add_div]
  rfl

theorem integrable_sum {I : Type*} (s : Finset I) (p : I → Pole)
    (h : ∀ i ∈ s, Integrable (sheet (p i))) :
    Integrable (sheet (∑ i ∈ s, p i)) := by
  rw [show sheet (∑ i ∈ s, p i) = fun t => ∑ i ∈ s, sheet (p i) t from funext (sheet_sum s p)]
  exact integrable_finsetSum s h

variable {D X : Type*} [Fintype D] (F : Level) (nodes : Finset X)
  (loc : X → ℝ) (owner : D → X) (partner : D ≃ D) (q : D → ℤ)

/-- A node receives 60, pays 10 per incidence, sends q and receives the
partner's contribution. The constants match the planar discharging rules. -/
def ledger : Pole :=
  (∑ x ∈ nodes, post F (loc x) 60) +
    ∑ d, post F (loc (owner d)) (q (partner d) - q d - 10)

/-- The width of the whole ledger is independent of the rule q and of the
placement of the bands. The incoming and outgoing credits cancel by transport. -/
theorem ledger_width :
    width F (ledger F nodes loc owner partner q) =
      60 * (nodes.card : ℝ) - 10 * (Fintype.card D : ℝ) := by
  unfold ledger
  rw [width_add F (integrable_sum _ _ (fun _ _ => integrable_post _ _ _))
      (integrable_sum _ _ (fun _ _ => integrable_post _ _ _)),
    width_sum F _ _ (fun _ _ => integrable_post _ _ _),
    width_sum F _ _ (fun _ _ => integrable_post _ _ _)]
  simp only [width_post, Int.cast_sub, Int.cast_ofNat, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [Equiv.sum_comp partner (fun d => (q d : ℝ))]
  ring

def balance (x : X) : ℤ :=
  60 + ∑ d ∈ Finset.univ.filter (fun d => owner d = x), (q (partner d) - q d - 10)

/-- Regroup in the module of poles before any integration. -/
theorem ledger_by_node (h : ∀ d, owner d ∈ nodes) :
    ledger F nodes loc owner partner q =
      ∑ x ∈ nodes, post F (loc x) (balance owner partner q x) := by
  unfold ledger
  rw [← Finset.sum_fiberwise_of_maps_to (g := owner) (s := Finset.univ) (t := nodes)
    (fun d _ => h d) (fun d => post F (loc (owner d)) (q (partner d) - q d - 10)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [balance, post_add, post_sum]
  congr 1
  exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]

theorem positive_balance (h : ∀ d, owner d ∈ nodes)
    (hp : 0 < width F (ledger F nodes loc owner partner q)) :
    ∃ x ∈ nodes, 0 < balance owner partner q x := by
  rw [ledger_by_node F nodes loc owner partner q h] at hp
  exact positive_entry F nodes loc (balance owner partner q) hp

end
end FourColorTheorem.TimeBands
