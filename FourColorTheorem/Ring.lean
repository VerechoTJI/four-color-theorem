import FourColorTheorem.Crossing

namespace FourColorTheorem
variable {V : Type} (G : SimpleGraph V) (S : Set V) (v : V)

/-- A cyclic list of five neighbors with an explicit noncrossing hypothesis.
The hypothesis concerns ordinary graph walks and does not mention colors. -/
structure RingFive (n : Fin 5 → V) : Prop where
  mem : ∀ i, neighbors G S v (n i)
  cover : ∀ x, neighbors G S v x → ∃ i, n i = x
  rim : ∀ i, G.Adj (n i) (n (i+1))
  separate : ∀ (i : Fin 5) (U : Set V), U ⊆ S →
    joins G U (n (i+1)) (n (i+3)) →
    ¬ joins G (S \ U) (n (i+2)) (n (i+4))

def LockedOn : Prop := ∀ c, ProperOn G S c → ∀ a b, Blocked G S v c a b

def CanMatch (n : Fin 5 → V) (i : Fin 5) : Prop :=
  ∃ c, ProperOn G S c ∧ c (n i) = c (n (i+2))

private def pick (x y u w : V) (j : Fin 4) :=
  if j = 0 then x else if j = 1 then y else if j = 2 then u else w

/-- Rotate a repeated color from positions 0,2 to positions 2,4. -/
theorem rotate_match {n : Fin 5 → V} (ring : RingFive G S v n)
    (locked : LockedOn G S v) (i : Fin 5) (m : CanMatch G S n i) :
    CanMatch G S n (i+2) := by
  obtain ⟨c, hc, same⟩ := m
  let x := n i
  let y := n (i+1)
  let z := n (i+2)
  let u := n (i+3)
  let w := n (i+4)
  let f := pick x y u w
  have cases5 (t : V) (h : neighbors G S v t) :
      t = x ∨ t = y ∨ t = z ∨ t = u ∨ t = w := by
    obtain ⟨j, rfl⟩ := ring.cover t h
    have enum : ∀ i j : Fin 5, j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 := by decide
    rcases enum i j with h|h|h|h|h <;> rw [h] <;> simp [x,y,z,u,w]
  have onto : Function.Surjective (c ∘ f) := by
    intro a
    obtain ⟨t, ht, et, rfl, _⟩ := locked c hc a a
    rcases cases5 t ⟨ht,et⟩ with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,same⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have inj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto, rfl⟩).1
  have uniq (j : Fin 4) (hj : j ≠ 0) (t : V) (ht : neighbors G S v t)
      (e : c t = c (f j)) : t = f j := by
    rcases cases5 t ht with rfl|rfl|rfl|rfl|rfl
    · exact congrArg f (inj (a₁ := 0) (a₂ := j) e)
    · exact congrArg f (inj (a₁ := 1) (a₂ := j) e)
    · exact (hj (inj (a₁ := j) (a₂ := 0) (e.symm.trans same.symm))).elim
    · exact congrArg f (inj (a₁ := 2) (a₂ := j) e)
    · exact congrArg f (inj (a₁ := 3) (a₂ := j) e)
  let U := {t | t ∈ S ∧ (c t = c y ∨ c t = c u)}
  have path : joins G U y u := by
    obtain ⟨t, ht, et, ct, s, hs, es, cs, h⟩ := locked c hc (c y) (c u)
    have sy : s = y := uniq 1 (by decide) s ⟨hs, es⟩ cs
    have tu : t = u := uniq 2 (by decide) t ⟨ht, et⟩ ct
    rw [sy,tu] at h
    exact Relation.ReflTransGen.mono (r := Step G S c (c y) (c u))
      (p := fun a b => a ∈ U ∧ b ∈ U ∧ G.Adj a b)
      (fun _ _ k => ⟨⟨k.1,k.2.2.2.1⟩,⟨k.2.1,k.2.2.2.2⟩,k.2.2.1⟩) _ _ h
  have other (t : V) (ht : t ∈ S) (h : c t = c z ∨ c t = c w) : t ∈ S \ U := by
    refine ⟨ht, fun hu => ?_⟩
    have k : c t = (c ∘ f) 0 ∨ c t = (c ∘ f) 3 :=
      h.imp (fun eq => eq.trans same.symm) id
    have l : c t = (c ∘ f) 1 ∨ c t = (c ∘ f) 2 := hu.2
    rcases k with k|k <;> rcases l with l|l <;>
      have eq := inj (k.symm.trans l) <;> contradiction
  let R := fun t => t ∈ S \ U ∧ joins G (S \ U) z t
  have closed : ∀ s t, R s → s ∈ S → t ∈ S → G.Adj s t → (c t = c z ∨ c t = c w) → R t :=
    fun _ t rs _ ht e h => ⟨other t ht h, rs.2.tail ⟨rs.1, other t ht h, e⟩⟩
  obtain ⟨d, hd, inside, outside⟩ := switch G S c (c z) (c w) hc R closed
  have rz : R z := ⟨other z (ring.mem _).1 (.inl rfl), .refl⟩
  have nw : ¬ R w := fun h => ring.separate i U (fun _ ht => ht.1) path h.2
  refine ⟨d, hd, ?_⟩
  rw [show i+2+2 = i+4 from (by decide : ∀ k : Fin 5, k+2+2 = k+4) i]
  change d z = d w
  rw [inside z rz, outside w nw, Function.comp_apply, Equiv.swap_apply_left]

/-- In a critical five-ring every individual diagonal can be monochromatic,
possibly in a different coloring for each diagonal. -/
theorem all_matches {n : Fin 5 → V} (ring : RingFive G S v n)
    (locked : LockedOn G S v) (color : ∃ c, ProperOn G S c) :
    ∀ i, CanMatch G S n i := by
  obtain ⟨c,hc⟩ := color
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (c ∘ n) (by simp)
  have seed : ∃ k, CanMatch G S n k := by
    have cases5 : ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 := by decide
    rcases cases5 i j ne with rfl|rfl|rfl|rfl
    · exact (hc (ring.mem _).1 (ring.mem _).1 (ring.rim i) eq).elim
    · exact (hc (ring.mem _).1 (ring.mem _).1 (ring.rim j) eq.symm).elim
    · exact ⟨i,c,hc,eq⟩
    · exact ⟨j,c,hc,eq.symm⟩
  obtain ⟨k,h₀⟩ := seed
  have next := rotate_match G S v ring locked
  have h₁ := next _ h₀
  have h₂ := next _ h₁
  have h₃ := next _ h₂
  have h₄ := next _ h₃
  intro t
  have orbit : ∀ k t : Fin 5, t = k ∨ t = k+2 ∨ t = k+2+2 ∨
      t = k+2+2+2 ∨ t = k+2+2+2+2 := by decide
  rcases orbit k t with rfl|rfl|rfl|rfl|rfl <;> assumption

/-- A diagonal that cannot be matched suffices to restore the central vertex. -/
theorem extend_ring {n : Fin 5 → V} (ring : RingFive G S v n)
    (hv : v ∉ S) (color : ∃ c, ProperOn G S c)
    (missing : ∃ i, ¬ CanMatch G S n i) : ∃ d, ProperOn G (insert v S) d := by
  by_contra bad
  have locked : LockedOn G S v := by
    intro c hc a b
    by_contra h
    exact bad (extend G S v c a b hv hc h)
  obtain ⟨i, hi⟩ := missing
  exact hi (all_matches G S v ring locked color i)


/-- If a vertex outside the center sees four rim vertices, a repeated
color can be moved to the omitted position. The other four then avoid
the color of that vertex, contradicting total obstruction. -/
theorem extend_common_neighbor {n : Fin 5 → V} (ring : RingFive G S v n)
    (hv : v ∉ S) (color : ∃ c, ProperOn G S c)
    (w : V) (hw : w ∈ S) (i : Fin 5)
    (sees : ∀ j, j ≠ i → G.Adj w (n j)) :
    ∃ d, ProperOn G (insert v S) d := by
  by_contra bad
  have locked : LockedOn G S v := by
    intro c hc a b
    by_contra h
    exact bad (extend G S v c a b hv hc h)
  obtain ⟨c,hc,eq⟩ := all_matches G S v ring locked color i
  obtain ⟨x,hx,e,h,_⟩ := locked c hc (c w) (c w)
  obtain ⟨j,rfl⟩ := ring.cover x ⟨hx,e⟩
  by_cases hj : j = i
  · subst j
    have ne : i + 2 ≠ i := (by decide : ∀ k : Fin 5, k + 2 ≠ k) i
    exact hc hw (ring.mem _).1 (sees _ ne) (h.symm.trans eq)
  · exact hc hw hx (sees j hj) h.symm

/-- A sufficient list of local configurations. Coverage is a separate hypothesis. -/
def Configuration : Prop :=
  Removable G S v ∨ ∃ n, RingFive G S v n ∧
    ∃ w ∈ S, ∃ i : Fin 5, ∀ j, j ≠ i → G.Adj w (n j)

theorem colorable_of_configuration [Fintype V]
    (cover : ∀ T : Finset V, T.Nonempty → ∃ w ∈ T, Configuration G (↑T \ {w}) w) :
    G.Colorable 4 := by
  by_contra bad
  obtain ⟨T, ht, critical⟩ := minimal_obstruction G bad
  obtain ⟨v, hv, config⟩ := cover T ht
  obtain ⟨color, lock⟩ := critical v hv
  rcases config with small | ⟨n, ring, w, hw, i, sees⟩
  · obtain ⟨f,hf⟩ := color
    exact not_removable_of_locked G _ v f (lock f hf) small
  · obtain ⟨d,hd⟩ := extend_common_neighbor G _ v ring (by simp) color w hw i sees
    have sub : ∀ x ∈ (↑T \ {v} : Set V), x ∈ insert v (↑T \ {v} : Set V) :=
      fun _ hx => Set.mem_insert_of_mem _ hx
    have dv := lock d (fun {_ _} hx hy e => hd (sub _ hx) (sub _ hy) e) (d v) (d v)
    obtain ⟨x,hx,e,h,_⟩ := dv
    exact hd (Set.mem_insert _ _) (sub _ hx) e h.symm

end FourColorTheorem
