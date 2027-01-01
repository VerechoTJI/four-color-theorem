import FourColorTheorem.Basic
import OAI.NumberTheory.Transcendence.Tensor.Layout

namespace FourColorTheorem
open OAI.NumberTheory.Transcendence.Tensor
variable {V : Type} (G : SimpleGraph V) (S : Set V) (v : V)
  (c : V → Fin 4) (a b : Fin 4)

def ProperOn : Prop := ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y

def Step (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ G.Adj x y ∧ (c x = a ∨ c x = b) ∧ (c y = a ∨ c y = b)

/-- Reachable from any a-colored neighbor, staying in the two-color subgraph. -/
def Region (y : V) : Prop :=
  ∃ x ∈ S, G.Adj v x ∧ c x = a ∧ Relation.ReflTransGen (Step G S c a b) x y

def Blocked : Prop :=
  ∃ y ∈ S, G.Adj v y ∧ c y = b ∧ Region G S v c a b y

theorem region_color {y : V} (hy : Region G S v c a b y) : c y = a ∨ c y = b := by
  obtain ⟨x, _, _, ha, h⟩ := hy
  cases h with
  | refl => exact Or.inl ha
  | tail _ e => exact e.2.2.2.2

/-- Use the two sides of a cut as ATG sites, with one atomic index per vertex. -/
theorem glueCut (R : V → Prop) (f g : V → Fin 4) :
    ∃ d : V → Fin 4, (∀ x, R x → d x = f x) ∧ (∀ x, ¬ R x → d x = g x) := by
  classical
  let site : V → Bool := fun x => decide (R x)
  let L := Layout.pi (fun x => Layout.atom (site x) (Fin 4))
  obtain ⟨d, hd⟩ := L.glue g (fun s => if s then f else g)
  have h (x : V) : d x = (if site x then f else g) x := hd (site x) x rfl
  exact ⟨d, fun x hx => by simpa [site, hx] using h x,
    fun x hx => by simpa [site, hx] using h x⟩

/-- Swap two colors on a union of components of their induced subgraph. -/
theorem switch (hc : ProperOn G S c) (R : V → Prop)
    (closed : ∀ x y, R x → x ∈ S → y ∈ S → G.Adj x y → (c y = a ∨ c y = b) → R y) :
    ∃ d, ProperOn G S d ∧ (∀ x, R x → d x = (Equiv.swap a b ∘ c) x) ∧
      (∀ x, ¬ R x → d x = c x) := by
  obtain ⟨d, inside, outside⟩ := glueCut R (Equiv.swap a b ∘ c) c
  have cross {x y} (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y)
      (rx : R x) (ry : ¬ R y) : d x ≠ d y := by
    have ny : ¬ (c y = a ∨ c y = b) := by
      intro h
      exact ry (closed x y rx hx hy e h)
    rw [inside x rx, outside y ry, Function.comp_apply,
      ← Equiv.swap_apply_of_ne_of_ne (show c y ≠ a from fun h => ny (.inl h))
        (show c y ≠ b from fun h => ny (.inr h))]
    exact (Equiv.swap a b).injective.ne (hc hx hy e)
  refine ⟨d, ?_, inside, outside⟩
  · intro x y hx hy e
    by_cases rx : R x <;> by_cases ry : R y
    · rw [inside x rx, inside y ry]
      exact (Equiv.swap a b).injective.ne (hc hx hy e)
    · exact cross hx hy e rx ry
    · exact (cross hy hx e.symm ry rx).symm
    · rw [outside x rx, outside y ry]
      exact hc hx hy e

theorem kempe (hc : ProperOn G S c) (free : ¬ Blocked G S v c a b) :
    ∃ d : V → Fin 4, ProperOn G S d ∧ ∀ x ∈ S, G.Adj v x → d x ≠ a := by
  let R := Region G S v c a b
  have closed : ∀ x y, R x → x ∈ S → y ∈ S → G.Adj x y → (c y = a ∨ c y = b) → R y := by
    intro x y rx hx hy e h
    have col := region_color G S v c a b rx
    obtain ⟨z, hz, ez, cz, path⟩ := rx
    exact ⟨z, hz, ez, cz, path.tail ⟨hx, hy, e, col, h⟩⟩
  obtain ⟨d, hd, inside, outside⟩ := switch G S c a b hc R closed
  refine ⟨d, hd, ?_⟩
  · intro x hx e
    by_cases rx : R x
    · rw [inside x rx, Function.comp_apply]
      intro h
      exact free ⟨x, hx, e, (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_right a b).symm), rx⟩
    · rw [outside x rx]
      exact fun h => rx ⟨x, hx, e, h, .refl⟩

theorem extend (hv : v ∉ S) (hc : ProperOn G S c) (free : ¬ Blocked G S v c a b) :
    ∃ d, ProperOn G (insert v S) d := by
  classical
  obtain ⟨d, hd, safe⟩ := kempe G S v c a b hc free
  refine ⟨Function.update d v a, ?_⟩
  intro x y hx hy e
  rcases Set.mem_insert_iff.mp hx with rfl | hxs <;>
    rcases Set.mem_insert_iff.mp hy with rfl | hys
  · exact (e.ne rfl).elim
  · simpa [Function.update, show y ≠ x from e.ne.symm] using (safe y hys e).symm
  · simpa [Function.update, show x ≠ y from e.ne] using safe x hxs e.symm
  · have nx : x ≠ v := fun h => hv (h ▸ hxs)
    have ny : y ≠ v := fun h => hv (h ▸ hys)
    simpa [Function.update, nx, ny] using hd hxs hys e

/-- A smallest uncolorable induced subgraph locks every pair in every deletion coloring. -/
theorem minimal_obstruction [Fintype V] (bad : ¬ G.Colorable 4) :
    ∃ T : Finset V, T.Nonempty ∧ ∀ w ∈ T,
      (∃ f, ProperOn G (↑T \ {w}) f) ∧
      ∀ f, ProperOn G (↑T \ {w}) f → ∀ i j, Blocked G (↑T \ {w}) w f i j := by
  classical
  let B := Finset.univ.filter (fun T : Finset V => ¬ ∃ f, ProperOn G ↑T f)
  have hu : (Finset.univ : Finset V) ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨f, hf⟩
    exact bad ⟨SimpleGraph.Coloring.mk f (fun e => hf (Finset.mem_univ _) (Finset.mem_univ _) e)⟩
  obtain ⟨T, ht, least⟩ := Finset.exists_min_image B Finset.card ⟨_, hu⟩
  have no := (Finset.mem_filter.mp ht).2
  refine ⟨T, ?_, ?_⟩
  · by_contra h
    exact no ⟨fun _ => 0, fun _ _ hx => (h ⟨_, hx⟩).elim⟩
  intro w hw
  constructor
  · by_contra hn
    apply (Finset.card_erase_lt_of_mem hw).not_ge
    apply least
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hn⟩
  · intro f hf i j
    by_contra free
    have h := extend G (↑T \ {w}) w f i j (by simp) hf free
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (show w ∈ (↑T : Set V) from hw)] at h
    exact no h

end FourColorTheorem
