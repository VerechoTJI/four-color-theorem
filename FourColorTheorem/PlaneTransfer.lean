import FourColorStudy.GraphSites
import FourColor.Discretize
import FourColor.Cube

/-!
# From finite plane drawings to finite hypermaps

A region model obtained from the arc drawing has at most one region
per vertex. We use this finite bound directly, so the graph theorem
does not need compactness of infinite maps.

The pullback uses the region construction and adjacency lemma in
DunpengCai/FourColorStudy (see vendor/fourcolor-study/NOTICE).
-/

namespace FourColorTheorem
open FourColorStudy FourColor.RealPlane

variable {V : Type*} {G : SimpleGraph V}

private def rep (M : PlaneRegionModel G) (v : V) : Point :=
  ⟨(M.vertex v).1, (M.vertex v).2⟩

theorem finiteRegions [Finite V] (M : PlaneRegionModel G) : FiniteSimpleMap M.toMap := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let f := fun i : ℕ => if h : i < n then rep M (e.symm ⟨i,h⟩) else (⟨0,0⟩ : Point)
  refine ⟨M.simpleMap, n, f, ?_⟩
  rintro z ⟨v,hv,_⟩
  refine ⟨(e v).val, (e v).isLt, ?_⟩
  have hf : f (e v).val = rep M v := by simp [f, (e v).isLt]
  rw [hf]
  exact ⟨v, M.mem_region v, hv⟩

/-- Choose a number for each color class and pull it back along the
chosen vertex representatives. This also works on the empty graph. -/
theorem pullback (M : PlaneRegionModel G) (col : ColorableWith 4 M.toMap) :
    G.Colorable 4 := by
  obtain ⟨k,hk,f,hf⟩ := col
  have valid (x : V) : cover k (rep M x) :=
    hk.coloring_consistent _ _ ⟨x, M.mem_region x, M.mem_region x⟩
  choose c bound val using fun x => hf _ (valid x)
  refine ⟨SimpleGraph.Coloring.mk (fun x => (⟨c x,bound x⟩ : Fin 4)) ?_⟩
  intro x y h e
  have eq : c x = c y := congrArg Fin.val e
  have hy : k (f (c x)) (rep M y) := eq.symm ▸ val y
  exact hk.coloring_adjacent (M.adjacent_of_adj h)
    (hk.map_trans (hk.map_sym (val x)) (rep M y) hy)

/-- This intermediate statement keeps the remaining problem finite. -/
theorem reduce_drawing [Finite V] (drawing : IsPlaneEmbeddable G) :
    ∃ (D : Type) (_ : Fintype D) (H : FourColor.Hypermap D),
      H.PlanarBridgelessPlainPrecubic ∧ (H.FourColorable → G.Colorable 4) := by
  obtain ⟨M⟩ := drawing.nonempty_region_model
  obtain ⟨D, ft, dec, H, geo, back⟩ := discretize_to_hypermap (finiteRegions M)
  refine ⟨_, inferInstance, H.cube, ?_, fun h => pullback M (back (H.cube_colorable h))⟩
  exact {
    planar := H.planar_cube.mpr geo.planar
    bridgeless := H.bridgeless_cube.mpr geo.bridgeless
    plain := H.plain_cube
    precubic := H.cube.cubic_precubic H.cubic_cube }

end FourColorTheorem
