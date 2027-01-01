import FourColorTheorem.Certificates
import FourColorTheorem.Relabel

/-!
# Four colors for plane drawings, hypermaps and maps of the real plane

The finite graph proof does not use compactness. The general graph and
map corollaries use two different compactness arguments.
-/

namespace FourColorTheorem
open FourColor FourColorStudy

/-- The four-color theorem for a finite simple graph drawn by simple arcs
in the real plane. The graph may be empty or disconnected. -/
theorem four_color_theorem {V : Type*} [Finite V] (G : SimpleGraph V)
    (drawing : IsPlaneEmbeddable G) : G.Colorable 4 :=
  (colorable_four_iff G).mpr (finite_graph_of_checks localChecks G drawing)

/-- A version allowing infinitely many vertices. -/
theorem four_color_any {V : Type*} (G : SimpleGraph V) (drawing : IsPlaneEmbeddable G) :
    G.Colorable 4 :=
  compactness_of_drawings (finite_graph_of_checks localChecks) G drawing

/-- Every bridgeless planar finite hypermap admits a face coloring. -/
theorem four_color_hypermap {D : Type*} [Fintype D] (G : Hypermap D)
    (shape : G.PlanarBridgeless) : G.FourColorable :=
  all_hypermaps (fun {_} _ H h => hypermap_of_checks localChecks H h) G shape

/-- The tensor contraction is positive on the entire bridgeless planar class. -/
theorem positive_partition {D : Type} [Fintype D] (G : Hypermap D)
    (shape : G.PlanarBridgeless) : 0 < Z G :=
  (partition_iff G).mpr (four_color_hypermap G shape)

open FourColor.RealPlane in
/-- The real-plane map version, with open connected regions and the
border/corner convention of Gonthier. -/
theorem four_color_map (m : Map) (hm : SimpleMap m) : ColorableWith 4 m :=
  map_of_checks localChecks m hm

end FourColorTheorem
