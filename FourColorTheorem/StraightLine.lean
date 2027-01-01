import FourColorStudy.GraphTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A verifiable straight-line drawing on an integer grid

The criterion is sufficient for drawings in general position. It is
used for examples only. The main theorem allows arbitrary simple arcs.
-/

namespace FourColorTheorem.Grid
open FourColorStudy unitInterval
noncomputable section

abbrev Point := ℤ × ℤ
def real (p : Point) : ℝ × ℝ := (p.1, p.2)

theorem real_inj : Function.Injective real := by
  intro a b h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  apply Prod.ext
  · exact_mod_cast (show (a.1 : ℝ) = b.1 from x)
  · exact_mod_cast (show (a.2 : ℝ) = b.2 from y)

/-- Signed twice-area of the triangle. -/
def det (p q r : Point) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def side (p q : Point) (z : ℝ × ℝ) : ℝ :=
  ((q.1 : ℝ) - p.1) * (z.2 - p.2) - ((q.2 : ℝ) - p.2) * (z.1 - p.1)

def segment (p q : Point) : Path (real p) (real q) where
  toFun t := ((1 - (t : ℝ)) * p.1 + t * (q.1 : ℝ), (1 - (t : ℝ)) * p.2 + t * (q.2 : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp [real]
  target' := by simp [real]

theorem segment_apply (p q : Point) (t : I) :
    segment p q t = ((1 - (t : ℝ)) * p.1 + t * (q.1 : ℝ),
      (1 - (t : ℝ)) * p.2 + t * (q.2 : ℝ)) := rfl

theorem segment_reverse (p q : Point) : segment q p = (segment p q).symm := by
  apply Path.ext
  funext t
  rw [Path.symm_apply, Function.comp_apply, segment_apply, segment_apply]
  apply Prod.ext <;> simp <;> ring

theorem segment_inj {p q : Point} (hne : p ≠ q) : Function.Injective (segment p q) := by
  intro s t e
  rw [segment_apply, segment_apply] at e
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  dsimp only at hx hy
  by_contra ne
  have n : (s : ℝ) - t ≠ 0 := sub_ne_zero.mpr (fun h => ne (Subtype.ext h))
  apply hne
  apply real_inj
  apply Prod.ext
  · apply (mul_left_cancel₀ n)
    change ((s : ℝ) - t) * p.1 = ((s : ℝ) - t) * q.1
    linarith only [hx]
  · apply (mul_left_cancel₀ n)
    change ((s : ℝ) - t) * p.2 = ((s : ℝ) - t) * q.2
    linarith only [hy]

theorem side_real (p q r : Point) : side p q (real r) = (det p q r : ℝ) := by
  simp [side, real, det]

theorem side_segment (p q r s : Point) (t : I) :
    side p q (segment r s t) = (1 - (t : ℝ)) * det p q r + (t : ℝ) * det p q s := by
  simp only [side, segment_apply, det, Int.cast_sub, Int.cast_mul]
  ring

theorem side_zero (p q : Point) {z} (h : z ∈ Set.range (segment p q)) : side p q z = 0 := by
  obtain ⟨t,rfl⟩ := h
  simp [side_segment, det, mul_comm]

/-- The two ends of the second segment are on the same closed side
of the first line, and at least one lies strictly on that side. -/
theorem end_of_meet {p q r s : Point}
    (h : 0 ≤ det p q r * det p q s) (off : det p q r ≠ 0 ∨ det p q s ≠ 0)
    {z} (a : z ∈ Set.range (segment p q)) (b : z ∈ Set.range (segment r s)) :
    z = real r ∨ z = real s := by
  obtain ⟨t,rfl⟩ := b
  by_cases l : t = 0
  · exact .inl (by rw [l, Path.source])
  by_cases u : t = 1
  · exact .inr (by rw [u, Path.target])
  have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun e => l (Subtype.ext e.symm))
  have hu : 0 < 1 - (t : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne t.2.2 (fun e => u (Subtype.ext e)))
  have e := side_zero p q a
  rw [side_segment] at e
  have h' : 0 ≤ (det p q r : ℝ) * det p q s := by exact_mod_cast h
  have z1 : (det p q r : ℝ) = 0 := by
    by_contra ne
    have m := congrArg (fun x : ℝ => x * det p q r) e
    nlinarith only [m, mul_pos hu (sq_pos_of_ne_zero ne), mul_nonneg ht.le h']
  rw [z1, mul_zero, zero_add] at e
  have z2 := (mul_eq_zero.mp e).resolve_left ht.ne'
  rcases off with hr | hs
  · exact (hr (by exact_mod_cast z1)).elim
  · exact (hs (by exact_mod_cast z2)).elim

variable {V : Type*} {G : SimpleGraph V} (p : V → Point)

/-- No third vertex on an edge line and a separating line for each
pair of edges. The integer comparisons are checked without rounding. -/
structure Certificate (G : SimpleGraph V) : Prop where
  injective : Function.Injective p
  collinear : ∀ u v, G.Adj u v → ∀ w, det (p u) (p v) (p w) = 0 → w = u ∨ w = v
  same_side : ∀ u v, G.Adj u v → ∀ x y, G.Adj x y →
    0 ≤ det (p u) (p v) (p x) * det (p u) (p v) (p y) ∨
    0 ≤ det (p x) (p y) (p u) * det (p x) (p y) (p v)

variable {p} (h : Certificate p G)
include h

theorem on_segment {u v w} (e : G.Adj u v)
    (a : real (p w) ∈ Set.range (segment (p u) (p v))) : w = u ∨ w = v := by
  apply h.collinear u v e w
  have z := side_zero _ _ a
  rw [side_real] at z
  exact_mod_cast z

theorem meet {u v x y} (e : G.Adj u v) (f : G.Adj x y)
    (diff : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)))
    (sign : 0 ≤ det (p u) (p v) (p x) * det (p u) (p v) (p y)) {z}
    (a : z ∈ Set.range (segment (p u) (p v))) (b : z ∈ Set.range (segment (p x) (p y))) :
    z ∈ ({real (p u),real (p v)} : Set _) ∩ {real (p x),real (p y)} := by
  have off : det (p u) (p v) (p x) ≠ 0 ∨ det (p u) (p v) (p y) ≠ 0 := by
    by_contra! both
    have hx := h.collinear u v e x both.1
    have hy := h.collinear u v e y both.2
    have hxy := f.ne
    grind
  rcases end_of_meet sign off a b with rfl | rfl
  · exact ⟨by rcases on_segment h e a with rfl | rfl <;> simp, by simp⟩
  · exact ⟨by rcases on_segment h e a with rfl | rfl <;> simp, by simp⟩

/-- A certificate supplies an actual continuous drawing by simple arcs. -/
theorem drawable : IsPlaneEmbeddable G := by
  refine ⟨⟨⟨real ∘ p, real_inj.comp h.injective⟩,
    fun {u v} _ => segment (p u) (p v), fun e => segment_inj (h.injective.ne e.ne),
    fun _ => segment_reverse _ _, fun e a => on_segment h e a, ?_⟩⟩
  intro u v x y e f diff z hz
  rcases h.same_side u v e x y f with l | r
  · exact meet h e f diff l hz.1 hz.2
  · have diff' : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by grind
    exact (meet h f e diff' r hz.2 hz.1).symm

end
end FourColorTheorem.Grid
