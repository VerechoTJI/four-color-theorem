import FourColor.Coloring

/-!
# Transport of finite hypermaps between universes

The tensor library works with small finite types. A bijection of darts
preserves the component counts in Euler's formula, the bridge condition
and the coloring constraints. Thus the final result applies to a dart
type in any universe.
-/

namespace FourColorTheorem
open FourColor

variable {X Y : Type*}

def relabel (G : Hypermap X) (e : Y ≃ X) : Hypermap Y where
  edge y := e.symm (G.edge (e y))
  node y := e.symm (G.node (e y))
  face y := e.symm (G.face (e y))
  edgeK y := by simp [G.edgeK]

private theorem transport_connect (e : Y ≃ X) {r : X → X → Prop} {s : Y → Y → Prop}
    (links : ∀ y z, r (e y) (e z) ↔ s y z) (y z : Y) :
    connect s y z ↔ connect r (e y) (e z) :=
  connect_iff_of_base (a := Set.univ) e.injective (fun _ _ _ _ => Set.mem_univ _)
    (fun x _ => e.surjective x) (fun a b _ => links a b) (Set.mem_univ _)

private theorem transport_count (e : Y ≃ X) {r : X → X → Prop} {s : Y → Y → Prop}
    (cr : ConnectSym r) (cs : ConnectSym s) (links : ∀ y z, r (e y) (e z) ↔ s y z) :
    nComp s Set.univ = nComp r Set.univ :=
  (nComp_adjunction cr cs e (a := Set.univ) (fun x _ => e.surjective x)
    (fun y z _ _ => transport_connect e links y z)).symm

theorem relabel_shape [Fintype X] [Fintype Y] (G : Hypermap X) (e : Y ≃ X)
    (hG : G.PlanarBridgeless) : (relabel G e).PlanarBridgeless := by
  have fc : ∀ a b, frel G.face (e a) (e b) ↔ frel (relabel G e).face a b :=
    fun a b => by simp [relabel, frel, Equiv.symm_apply_eq]
  constructor
  · have cg := transport_count e G.glinkC (relabel G e).glinkC
      (fun a b => by simp [Hypermap.glink, relabel, Equiv.symm_apply_eq])
    have ce := transport_count e G.cedge_sym (relabel G e).cedge_sym
      (fun a b => by simp [relabel, frel, Equiv.symm_apply_eq])
    have cn := transport_count e G.cnode_sym (relabel G e).cnode_sym
      (fun a b => by simp [relabel, frel, Equiv.symm_apply_eq])
    have cf := transport_count e G.cface_sym (relabel G e).cface_sym fc
    unfold Hypermap.Planar Hypermap.genus Hypermap.eulerLhs Hypermap.eulerRhs fcard
    rw [cg, ce, cn, cf, Fintype.card_congr e]
    exact hG.planar
  · rintro ⟨y,hy⟩
    apply hG.bridgeless
    refine ⟨e y, ?_⟩
    have l := (transport_connect e fc y _).mp hy
    simpa only [relabel, Equiv.apply_symm_apply] using l

theorem coloring_of_relabel (G : Hypermap X) (e : Y ≃ X) (h : (relabel G e).FourColorable) :
    G.FourColorable := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k ∘ e.symm, fun x => ?_, fun x => ?_⟩
  · simpa only [relabel, Function.comp_apply, Equiv.apply_symm_apply] using hk.1 (e.symm x)
  · simpa only [relabel, Function.comp_apply, Equiv.apply_symm_apply] using hk.2 (e.symm x)

/-- A universe-polymorphic statement from the small-dart version. -/
theorem all_hypermaps
    (small : ∀ {D : Type} [Fintype D] (H : Hypermap D), H.PlanarBridgeless → H.FourColorable)
    [Fintype X] (G : Hypermap X) (h : G.PlanarBridgeless) : G.FourColorable := by
  let e := (Fintype.equivFin X).symm
  exact coloring_of_relabel G e (small _ (relabel_shape G e h))

end FourColorTheorem
