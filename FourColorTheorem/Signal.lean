import FourColorTheorem.Kempe
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Poles

namespace FourColorTheorem
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
noncomputable section
open scoped Classical

abbrev Pair := Fin 4 × Fin 4

def start (p : Pair) : ℝ := ((4 * p.1.val + p.2.val : ℕ) : ℝ)

def slot (F : Level) (p : Pair) : Cell :=
  .time ⟨F, F.res 1, start p, start p + 1, lt_add_one _⟩

def pulse (F : Level) (allowed : Pair → Prop) (p : Pair) : Pole :=
  if allowed p then (slot F p).pole else 0

def signal (F : Level) (allowed : Pair → Prop) : Pole :=
  ∑ p, pulse F allowed p

theorem pin_iff (F : Level) (allowed : Pair → Prop) :
    Pin (signal F allowed) ↔ ∀ p, ¬ allowed p := by
  constructor
  · intro pin p hp
    let t : Time := (start p, 1)
    have ht : Sum.inr t ∈ (slot F p).set :=
      ⟨t, ⟨⟨le_rfl, lt_add_one _⟩, rfl⟩, rfl⟩
    have h := pin t
    unfold signal at h
    rw [Submodule.coe_sum, Finset.sum_apply] at h
    have pos (q : Pair) (_ : q ∈ Finset.univ) :
        0 ≤ (pulse F allowed q).val (.inr t) := by
      unfold pulse
      split
      · change 0 ≤ (slot F q).set.indicator (1 : Label → ℝ) (.inr t)
        simp only [Set.indicator, Pi.one_apply]
        split <;> simp
      · exact le_rfl
    have z := (Finset.sum_eq_zero_iff_of_nonneg pos).mp h p (Finset.mem_univ _)
    simp only [pulse, hp, ↓reduceIte] at z
    change (slot F p).set.indicator (1 : Label → ℝ) (.inr t) = 0 at z
    simp [ht] at z
  · intro h t
    simp [signal, pulse, h]

variable {V : Type} (G : SimpleGraph V) (v : V) (F : Level)

/-- Exact criterion for extending some coloring of the vertex deletion. -/
theorem colorable_iff_signal :
    G.Colorable 4 ↔ ∃ c, ProperOn G {v}ᶜ c ∧
      ¬ Pin (signal F fun p => ¬ Blocked G {v}ᶜ v c p.1 p.2) := by
  constructor
  · rintro ⟨c⟩
    refine ⟨c, fun _ _ _ _ e => c.valid e, ?_⟩
    intro h
    apply (pin_iff F _).mp h (c v, c v)
    rintro ⟨y, _, e, eq, _⟩
    exact c.valid e eq.symm
  · rintro ⟨c, hc, h⟩
    rw [pin_iff] at h
    obtain ⟨p, free⟩ := not_forall.mp h
    obtain ⟨d, hd⟩ := extend G {v}ᶜ v c p.1 p.2 (by simp) hc (not_not.mp free)
    have all (x : V) : x ∈ insert v ({v}ᶜ : Set V) := by
      by_cases hx : x = v <;> simp [hx]
    exact ⟨SimpleGraph.Coloring.mk d fun e => hd (all _) (all _) e⟩

end
end FourColorTheorem
