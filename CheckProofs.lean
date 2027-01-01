import Research

open FourColorTheorem

universe u

-- A separate check of the statements, including the palette and edge condition.
example : FourColorStudy.GraphFourColorStatement.{u} := by
  intro V _ G drawing
  exact (FourColorStudy.colorable_four_iff G).mp (four_color_theorem G drawing)

example : FourColorStudy.MapFourColorStatement := four_color_map

example {V : Type u} (G : SimpleGraph V) (drawing : FourColorStudy.IsPlaneEmbeddable G) :
    ∃ c : V → Fin 4, ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y :=
  (FourColorStudy.colorable_four_iff G).mp (four_color_any G drawing)

#check @four_color_theorem
#check @four_color_any
#check @four_color_map
#check @four_color_hypermap

#print axioms four_color_theorem
#print axioms four_color_any
#print axioms four_color_map
#print axioms four_color_hypermap
#print axioms positive_partition
#print axioms localChecks
#print axioms ATG.amalgamate
#print axioms ATG.boundary_res
#print axioms ATG.lifts_card
#print axioms ATG.liftPole_width
#print axioms time_pos_iff_width
#print axioms read_edges
#print axioms edgePole_width
#print axioms edge_time_iff
#print axioms edge_time_of_checks
#print axioms edge_width_count
#print axioms edge_width_pos
#print axioms count_colorings
#print axioms graph_partition_count
#print axioms TimeBands.hasLevel
#print axioms total_width
#print axioms positive_face
#print axioms read_score
#print axioms four_positive_of_width
#print axioms width_unique
#print axioms weights_eq_sacWidth
#print axioms sacWidth_strict
#print axioms total_sac_width
#print axioms four_positive_faces
#print axioms positive_bounded_face
#print axioms capacity_of_width
#print axioms remaining_faces
#print axioms after_exclusions
#print axioms last_arity
#print axioms impossible_at_twelve
#print axioms coloringPole_sup
#print axioms overlap_iff
#print axioms Separation.join
#print axioms Separation.contract
#print axioms Separation.read_width
#print axioms Separation.clique_sum
#print axioms SplitClique.count
#print axioms FinitePoints.relations_eq_ker
#print axioms FinitePoints.coordinates
#print axioms ColorAlgebra.dimension_four
#print axioms ColorAlgebra.equations_iff
#print axioms Icosahedron.dimension
#print axioms width_eq_dimension
#print axioms sac_count
#print axioms sac_dimension
#print axioms plane_width_pos
#print axioms plane_boundary_width
#print axioms plane_equations
#print axioms plane_dimension
#print axioms plane_triangle
#print axioms Enumeration.succeeds
#print axioms paint
#print axioms paint_extending
#print axioms plane_common_time
#print axioms plane_signal
#print axioms planar_signal_extension
#print axioms sharp
#print axioms five_not_plane
#print axioms complete_palette_count
#print axioms Diamond.planar
#print axioms Diamond.count
#print axioms Diamond.extensions
#print axioms Diamond.width
#print axioms Tetrahedron.count
#print axioms empty_partition
#print axioms SplitClique.disjoint_tests
#print axioms Enumeration.count
#print axioms Clique.factor
#print axioms Icosahedron.coloring_count
#print axioms Icosahedron.planar
#print axioms Icosahedron.from_drawing
#print axioms Example.planar_switch

#print axioms kempe
#print axioms minimal_obstruction
#print axioms colorable_of_order
#print axioms colorable_of_configuration
#print axioms all_matches
#print axioms extend_common_neighbor
#print axioms pin_iff
#print axioms colorable_iff_signal
#print axioms signal_extension
#print axioms pinned_ring
#print axioms Example.deletion
#print axioms Example.two_outcomes
#print axioms Example.still_colorable
#print axioms Icosahedron.colored
#print axioms Icosahedron.uncovered

#print axioms BoundaryCounts.normalize
#print axioms BoundaryCounts.fixed_counts
#print axioms FirstConfiguration.program
#print axioms FirstConfiguration.from_program
#print axioms FirstConfiguration.adj_iff
#print axioms FirstConfiguration.planar
#print axioms FirstConfiguration.rim_cycle
#print axioms FirstConfiguration.stuck
#print axioms FirstConfiguration.valid
#print axioms FirstConfiguration.unique
#print axioms FirstConfiguration.ring_count
#print axioms FirstConfiguration.boundary_counts
#print axioms FirstConfiguration.count
#print axioms FirstConfiguration.width
