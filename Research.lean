import FourColorTheorem
import FourColorTheorem.Example

namespace FourColorTheorem
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

/-- A non-pinned signal witnesses a legal two-color switch for this deletion. -/
theorem signal_extension {V : Type} (G : SimpleGraph V) (S : Set V) (v : V)
    (F : Level) (hv : v ∉ S) :
    (∃ d, ProperOn G (insert v S) d) ↔
    ∃ c, ProperOn G S c ∧ ¬ Pin (signal F fun p => ¬ Blocked G S v c p.1 p.2) := by
  constructor
  · rintro ⟨d,hd⟩
    have sub : ∀ x ∈ S, x ∈ insert v S := fun _ hx => Set.mem_insert_of_mem _ hx
    refine ⟨d, fun {_ _} hx hy e => hd (sub _ hx) (sub _ hy) e, ?_⟩
    intro pin
    apply (pin_iff F _).mp pin (d v, d v)
    rintro ⟨x,hx,e,h,_⟩
    exact hd (Set.mem_insert _ _) (sub _ hx) e h.symm
  · rintro ⟨c,hc,h⟩
    rw [pin_iff] at h
    obtain ⟨p,free⟩ := not_forall.mp h
    exact extend G S v c p.1 p.2 hv hc (not_not.mp free)

/-- Total pinning over all deletion colorings forces all five diagonal patterns. -/
theorem pinned_ring {V : Type} (G : SimpleGraph V) (S : Set V) (v : V)
    (F : Level) {n : Fin 5 → V} (ring : RingFive G S v n)
    (color : ∃ c, ProperOn G S c)
    (pins : ∀ c, ProperOn G S c → Pin (signal F fun p => ¬ Blocked G S v c p.1 p.2)) :
    ∀ i, CanMatch G S n i := by
  apply all_matches G S v ring _ color
  intro c hc a b
  exact not_not.mp ((pin_iff F _).mp (pins c hc) (a,b))

/-- The drawing supplies an extendible deletion coloring on any vertex
subset. This conclusion does not require the earlier ring hypotheses. -/
theorem planar_signal_extension {V : Type} (G : SimpleGraph V)
    (h : FourColorStudy.IsPlaneEmbeddable G) (S : Set V) (v : V)
    (F : Level) (hv : v ∉ S) :
    ∃ c, ProperOn G S c ∧ ¬ Pin (signal F fun p => ¬ Blocked G S v c p.1 p.2) := by
  apply (signal_extension G S v F hv).mp
  obtain ⟨k⟩ := four_color_any G h
  exact ⟨k, fun _ _ _ _ e => k.valid e⟩

end FourColorTheorem
