import BanachProjection

/-!
  BanachProjection/Audit.lean
  Independent axiom verification for every theorem in `BanachProjection.lean`.
  Expected output: zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`,
  zero custom axioms (at most `[propext, Quot.sound]`, or no axioms at all).
-/

#print axioms BanachProjection.max_area_sum_le_three
#print axioms BanachProjection.quadrant_perimeter_algebra
#print axioms BanachProjection.quadrant_denom_lower
#print axioms BanachProjection.quadrant_perimeter_bound
#print axioms BanachProjection.cubic_positivity_identity
#print axioms BanachProjection.cubic_positivity_certificate
#print axioms BanachProjection.self_perimeter_distance_main_ineq
#print axioms BanachProjection.self_perimeter_distance_strict
#print axioms BanachProjection.trace_duality_2d_bound
#print axioms BanachProjection.projection_to_bm_rearrangement
#print axioms BanachProjection.self_perimeter_to_bm_distance
#print axioms BanachProjection.codim1_row_lower_bound
#print axioms BanachProjection.codim1_projection_lower_bound
#print axioms BanachProjection.codim1_sharper_than_conj
#print axioms BanachProjection.octagon_denom_pos
#print axioms BanachProjection.octagon_lam_lt_four_thirds
#print axioms BanachProjection.octagon_lam_times_perim_eq_eight
#print axioms BanachProjection.octagon_projection_matrix_identities
#print axioms BanachProjection.octagon_dist_le_codim1_bound
#print axioms BanachProjection.octagon_two_minus_lam_pos
#print axioms BanachProjection.diag_dominant_pivot_step
#print axioms BanachProjection.perturbation_bm_stability
#print axioms BanachProjection.circumscribed_rect_bm_bound
#print axioms BanachProjection.self_perimeter_linear_bound
#print axioms BanachProjection.linear_bound_strictly_tighter_than_hyperbolic
#print axioms BanachProjection.stronger_2d_bm_bound_and_gap
#print axioms BanachProjection.hyperoctahedral_Qm_row2_lower_bound
#print axioms BanachProjection.hyperoctahedral_Qm_phase_and_distance_chain
