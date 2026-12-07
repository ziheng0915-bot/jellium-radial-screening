/-
  Jellium.AxiomAudit
  ==================
  Prints the Lean 4 kernel axiom dependency set for the 25 listed declarations in `lean_jellium`.
  Expected allowlist: empty set or subset of `{propext, Classical.choice, Quot.sound}`
  (no `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms).
-/

import Jellium

#print axioms Jellium.OrdField.concave_quad_ge_corners
#print axioms Jellium.GuardedPeeling.angular_corners_bound
#print axioms Jellium.GuardedPeeling.tammes13_threshold_valid
#print axioms Jellium.GuardedPeeling.tammes14_threshold_valid
#print axioms Jellium.GuardedPeeling.guarded_layer_peeling
#print axioms Jellium.SmoothingAndPairing.sinc4_real_cone_preserved
#print axioms Jellium.SmoothingAndPairing.symm_smoothing_loss_id
#print axioms Jellium.SmoothingAndPairing.symm_smoothing_loss_bound
#print axioms Jellium.SmoothingAndPairing.pairing_identity_lower_bound
#print axioms Jellium.SmoothingAndPairing.strict_separation_theorem
#print axioms Jellium.Bernstein.bernstein_nonneg
#print axioms Jellium.Bernstein.bernstein_outward_sound
#print axioms Jellium.Bernstein.evalBernstein_subLeft
#print axioms Jellium.Bernstein.evalBernstein_subRight
#print axioms Jellium.Bernstein.bernstein_tree_sound
#print axioms Jellium.Certificates.checkBTree_sound
#print axioms Jellium.Certificates.delsarte15_bernstein_nonneg
#print axioms Jellium.Certificates.delsarte16_bernstein_nonneg
#print axioms Jellium.Certificates.ramsey_rec_3_4_eq_10
#print axioms Jellium.Certificates.four_colour_gram_rank3_impossible
#print axioms Jellium.Certificates.s168_normalized
#print axioms Jellium.Certificates.s168_all_164_bands_valid
#print axioms Jellium.Certificates.s168_scaled_objective_le_1448089485043
#print axioms Jellium.StrictSeparation.exact_endpoint_gate_primary
#print axioms Jellium.StrictSeparation.strict_separation_primary
