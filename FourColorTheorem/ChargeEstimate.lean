import FourColorTheorem.PlaneCharge

/-!
# How many faces remain positive?

With at most five units coming in along each dart and at least five
darts on each face, even the most favorable balance of a single face
is at most 35. We dominate the entire pole, pointwise on all labels,
by a sum of weighted cells of the positive faces. A face of arity n
can contribute at most 5 (12 - n) units. Their total width forces the
sum of 12 - n to reach 24, even if some arities are already excluded.

We first work with an arbitrary monotone linear functional on poles
that reads the prescribed SAC cell masses. This makes the properties
required of the actual SAC width explicit.
-/

namespace FourColorTheorem
open FourColor TimeBands
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open scoped Classical
noncomputable section

theorem post_mono (F : Level) (a : ℝ) : Monotone (post F a) := by
  intro x y h l
  change (x : ℝ) * (unitCell F a).pole.val l ≤ (y : ℝ) * (unitCell F a).pole.val l
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast h)
  simp only [Cell.pole, Set.indicator, Pi.one_apply]
  split <;> simp

variable {D : Type} [Fintype D] (G : Hypermap D)

def credit : Face G → ℤ := balance (owner G) (across G) G.dscore1
def positiveFaces := Finset.univ.filter fun s => 0 < credit G s

/-- A bound for every face, with no minimality assumption. -/
theorem credit_bound (cap : ∀ d, G.dscore1 d ≤ 5) (d : D) :
    credit G (owner G d) ≤ 60 - 5 * (G.arity d : ℤ) := by
  have cnt : (Finset.univ.filter (fun y => G.cface d y)).card = G.arity d := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  have adj : (∑ y ∈ Finset.univ.filter (fun y => G.cface d y), G.dscore2 y) ≤
      ∑ _y ∈ Finset.univ.filter (fun y => G.cface d y), (5 : ℤ) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 : 0 ≤ G.dscore1 y := Int.natCast_nonneg _
    exact (sub_le_self _ h0).trans (cap (G.edge y))
  rw [Finset.sum_const, cnt, nsmul_eq_mul] at adj
  rw [credit, balance_eq, Hypermap.dscore]
  push_cast
  linarith

variable (F : Level)

/-- Upper bound in units of five, truncated to zero for arities above twelve. -/
def capacity (s : Face G) : ℕ := 12 - s.1.ncard

theorem capacity_owner (d : D) : capacity G (owner G d) = 12 - G.arity d := rfl

theorem dominate_profile (cap : ∀ d, G.dscore1 d ≤ 5) :
    profile F G ≤ ∑ s ∈ positiveFaces G, post F (location F G s) (5 * (capacity G s : ℤ)) := by
  rw [profile, ledger_by_node F _ _ _ _ _ (fun _ => Finset.mem_univ _)]
  intro l
  simp only [positiveFaces, Submodule.coe_sum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  split
  next =>
    obtain ⟨d,rfl⟩ := owner_surj G s
    refine post_mono F _ ((credit_bound G cap d).trans ?_) l
    rw [capacity_owner]
    omega
  next hn =>
    have hi := post_mono F (location F G s) (le_of_not_gt hn) l
    simpa only [post, Int.cast_zero, zero_smul, Submodule.coe_zero, Pi.zero_apply, credit] using hi

variable (W : Pole →ₗ[ℝ] ℝ) (cell : ∀ c : Cell, W c.pole = c.mass)
include cell

/-- On the time cells of the ledger, the global width and the normalized
integral along the identity sheet agree. -/
theorem evaluate_post (a : ℝ) (z : ℤ) : W (post F a z) = (z : ℝ) := by
  rw [post, map_smul, cell, unit_mass, smul_eq_mul, mul_one]

theorem profile_width_eq : W (profile F G) = width F (profile F G) := by
  rw [profile, ledger_by_node F _ _ _ _ _ (fun _ => Finset.mem_univ _),
    map_sum, width_sum F _ _ (fun _ _ => integrable_post _ _ _)]
  exact Finset.sum_congr rfl fun _ _ => (evaluate_post F W cell _ _).trans (width_post F _ _).symm

include F W in
/-- Count the remaining capacity after dropping all nonpositive faces.
No minimum degree is required in this step. -/
theorem capacity_of_width (mono : Monotone W) (hG : G.PlanarPlainCubicConnected)
    (cap : ∀ d, G.dscore1 d ≤ 5) : 24 ≤ ∑ s ∈ positiveFaces G, capacity G s := by
  have h := mono (dominate_profile G F cap)
  rw [profile_width_eq G F W cell, total_width F G hG, map_sum] at h
  simp only [evaluate_post F W cell, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    ← Finset.mul_sum, ← Nat.cast_sum] at h
  have hr : (24 : ℝ) ≤ ((∑ s ∈ positiveFaces G, capacity G s : ℕ) : ℝ) := by linarith
  exact_mod_cast hr

include F W in
/-- Once all positive arities below k have been excluded, each remaining
face contributes at most 12 - k. Taking k = 12 yields a contradiction. -/
theorem remaining_faces (mono : Monotone W) (hG : G.PlanarPlainCubicConnected)
    (cap : ∀ d, G.dscore1 d ≤ 5) (k : ℕ)
    (left : ∀ d, 0 < G.dscore d → k ≤ G.arity d) :
    24 ≤ (positiveFaces G).card * (12 - k) := by
  refine (capacity_of_width G F W cell mono hG cap).trans ?_
  calc
    _ ≤ ∑ _s ∈ positiveFaces G, (12 - k) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨d,rfl⟩ := owner_surj G s
      have good : 0 < credit G (owner G d) := (Finset.mem_filter.mp hs).2
      rw [credit, balance_eq] at good
      rw [capacity_owner]
      exact Nat.sub_le_sub_left (left d good) _
    _ = _ := by simp

include F W in
theorem four_positive_of_width (mono : Monotone W) (hG : G.PlanarPlainCubicConnected)
    (minDeg : ∀ d, 5 ≤ G.arity d) (cap : ∀ d, G.dscore1 d ≤ 5) :
    4 ≤ (positiveFaces G).card := by
  have h := remaining_faces G F W cell mono hG cap 5 (fun d _ => minDeg d)
  omega

end
end FourColorTheorem
