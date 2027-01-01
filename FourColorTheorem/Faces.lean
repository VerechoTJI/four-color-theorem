import FourColor.Coloring
import FourColorTheorem.Contraction

/-!
# The face tensor of a finite hypermap

The ATG sites are the actual orbits of the face permutation. A dart and
its edge successor read the colors at their two sites. The contraction
sums over independent labels on darts, then over the colors at the sites.
-/

namespace FourColorTheorem
open FourColor
open scoped Classical
noncomputable section

variable {D : Type} [Fintype D] (G : Hypermap D)

def faces : Finset (Set D) := Finset.univ.image (comp (frel G.face))

abbrev Face := ↥(faces G)

def owner (d : D) : Face G := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩

theorem owner_eq {d e : D} : owner G d = owner G e ↔ G.cface d e :=
  Subtype.ext_iff.trans (comp_eq_iff G.cface_sym)

theorem owner_surj : Function.Surjective (owner G) := by
  rintro ⟨s,hs⟩
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨d,rfl⟩

theorem card_face : Fintype.card (Face G) = fcard G.face Set.univ := by
  rw [Fintype.card_coe, ← Set.ncard_coe_finset, faces, Finset.coe_image, Finset.coe_univ]
  rfl

def across : D ≃ D := Equiv.ofBijective G.edge G.edgeI.bijective_of_finite

/-- The face tensor's partition function. -/
def Z : ℕ := ATG.partition (owner G) (owner G ∘ G.edge) Color

def Proper (c : Face G → Color) : Prop :=
  ∀ d, c (owner G d) ≠ c (owner G (G.edge d))

theorem proper_iff (c : Face G → Color) : Proper G c ↔ G.Coloring (c ∘ owner G) := by
  constructor
  · intro hc
    exact ⟨fun d => (hc d).symm, fun d =>
      congrArg c ((owner_eq G).mpr (G.cfaceC.mpr (fconnect1 G.face d)))⟩
  · exact fun hc d => (hc.1 d).symm

/-- Colorings by sites and invariant dart colorings have the same multiplicities. -/
def coloringEquiv : {c // Proper G c} ≃ {k // G.Coloring k} := by
  refine Equiv.ofBijective (fun c => ⟨c.1 ∘ owner G, (proper_iff G _).mp c.2⟩) ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    funext s
    obtain ⟨d,rfl⟩ := owner_surj G s
    exact congrFun (congrArg Subtype.val h) d
  · rintro ⟨k,hk⟩
    choose rep hrep using owner_surj G
    have eq : (k ∘ rep) ∘ owner G = k :=
      funext fun d => G.coloring_cface hk ((owner_eq G).mp (hrep (owner G d)))
    exact ⟨⟨k ∘ rep, (proper_iff G _).mpr (eq.symm ▸ hk)⟩, Subtype.ext eq⟩

theorem partition_iff : 0 < Z G ↔ G.FourColorable := by
  rw [Z, ATG.partition_pos]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_, (proper_iff G c).mp hc⟩
  · rintro ⟨k,hk⟩
    exact ⟨_, ((coloringEquiv G).symm ⟨k,hk⟩).2⟩

end
end FourColorTheorem
