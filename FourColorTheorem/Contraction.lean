import OAI.NumberTheory.Transcendence.Tensor.Layout

/-!
# Local tensor contraction for coloring

Each directed edge initially has two independent color labels. An ATG site
is a vertex. Its factor asks that every incident label equal the site's
chosen color. The resulting restriction of the tensor product of edge
tests is the indicator of proper colorings.
-/

namespace FourColorTheorem.ATG
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section

section LocalMap
variable {S X Y : Type} [Fintype S] (L : Layout S X) (M : Layout S Y) (f : Y → X)

/-- Each factor has access only to the coordinates visible at its site. -/
def delta (s : S) (z : X × Y) : ℕ := if L.rel s z.1 (f z.2) then 1 else 0

def kernel (z : X × Y) : ℕ := ∏ s, delta L f s z

theorem kernel_pure (h : M.Local L f) : (L.prod M).Pure (kernel L f) := by
  refine ⟨Finset.univ, 1, delta L f, ?_, fun z => (one_mul _).symm⟩
  intro s x y hxy
  have hr : L.rel s x.1 y.1 := hxy.1
  have hf : L.rel s (f x.2) (f y.2) := h s hxy.2
  have he : L.rel s x.1 (f x.2) ↔ L.rel s y.1 (f y.2) :=
    ⟨fun a => L.trans (L.symm hr) (L.trans a hf),
     fun b => L.trans hr (L.trans b (L.symm hf))⟩
  simp only [delta, he]

theorem kernel_eq (x : X) (y : Y) : kernel L f (x,y) = if x = f y then 1 else 0 := by
  by_cases hx : x = f y
  · subst x
    simp [kernel, delta]
  · have missing : ¬ ∀ s, L.rel s x (f y) := fun h => hx (L.separate h)
    obtain ⟨s,hs⟩ := not_forall.mp missing
    simp only [hx, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [delta, hs])

variable [Fintype X] (T : X → ℕ)

def contract (y : Y) : ℕ := ∑ x, T x * kernel L f (x,y)

theorem restriction (h : M.Local L f) : L.Res T M (contract L f T) :=
  (Layout.res_iff L M T _).mpr ⟨kernel L f, kernel_pure L M f h, fun _ => rfl⟩

theorem contract_eq (y : Y) : contract L f T y = T (f y) := by
  simp [contract, kernel_eq]

end LocalMap

section EdgeNetwork
variable {D S C : Type} [Fintype D] [Fintype S] [Fintype C]
  (src dst : D → S)

/-- Endpoint order matters for the layout, even for an undirected graph. -/
def edgeLayout (C : Type) : Layout S (D → C × C) :=
  Layout.pi fun d => Layout.wire (src d) (dst d) C

def vertexLayout (S C : Type) : Layout S (S → C) := Layout.shared id C

def copies (c : S → C) (d : D) := (c (src d), c (dst d))

omit [Fintype D] [Fintype S] [Fintype C] in
theorem copies_local :
    (vertexLayout S C).Local (edgeLayout src dst C) (copies src dst) := by
  intro s x y h d
  exact ⟨fun eq => h (src d) eq, fun eq => h (dst d) eq⟩

def unequal (p : C × C) : ℕ := if p.1 = p.2 then 0 else 1

def edgeTests (D C : Type) [Fintype D] : (D → C × C) → ℕ :=
  tpi (fun _ => unequal)

def boundary (C : Type) [Fintype C] : (S → C) → ℕ :=
  contract (edgeLayout src dst C) (copies src dst) (edgeTests D C)

theorem boundary_res (C : Type) [Fintype C] :
    (edgeLayout src dst C).Res (edgeTests D C) (vertexLayout S C) (boundary src dst C) :=
  restriction _ _ _ _ (copies_local src dst)

theorem boundary_eq (c : S → C) :
    boundary src dst C c = if ∀ d, c (src d) ≠ c (dst d) then 1 else 0 := by
  rw [boundary, contract_eq, edgeTests, tpi_apply]
  split
  next h => exact Finset.prod_eq_one fun d _ => by simp [unequal, copies, h d]
  next h =>
    obtain ⟨d, he⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [unequal, copies, not_not.mp he])

def partition (C : Type) [Fintype C] : ℕ := ∑ c : S → C, boundary src dst C c

theorem partition_pos (C : Type) [Fintype C] :
    0 < partition src dst C ↔ ∃ c : S → C, ∀ d, c (src d) ≠ c (dst d) := by
  constructor
  · intro h
    by_contra no
    have z : partition src dst C = 0 :=
      Finset.sum_eq_zero fun c _ => by simp only [boundary_eq, show ¬ ∀ d, c (src d) ≠ c (dst d) from fun p => no ⟨c,p⟩, ↓reduceIte]
    exact (Nat.ne_of_gt h) z
  · rintro ⟨c,hc⟩
    have pos : 0 < boundary src dst C c := by simp [boundary_eq, hc]
    exact pos.trans_le (Finset.single_le_sum (f := boundary src dst C)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))

end EdgeNetwork
end
end FourColorTheorem.ATG
