import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PheroHash.Security.PH256Completions
import PheroHash.Security.PH256CapacityBridge
import PheroHash.Security.PH256Batched
import PheroHash.Security.PH256CapacityPair
import PheroHash.Security.PH256CapacityFingerprint
import PheroHash.Security.PH256CapacityTail
import PheroHash.Security.PH256FoldedDiff
import PheroHash.Security.PH256CapacityPacking
import PheroHash.Security.PH256WordModel
import PheroHash.Security.PH256SecurityScope
import PheroHash.Security.PH256WorkModel
import PheroHash.Research.ParameterizedGames
import PheroHash.Research.BalancedTree
import PheroHash.Research.NTTFoundation
import PheroHash.Research.PublicSampling
import PheroHash.Research.ConcreteSecurity
import PheroHash.Research.ModuleSIS

/-! Fail the build if any principal transcript theorem depends on
an axiom other than the standard Lean logical axioms. In particular,
neither a native computation axiom nor sorryAx is permitted here. -/
open Lean

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    `PheroHash.Security.UniformSampler.paths_prefix_count,
    `PheroHash.Security.PH256Transcript.ideal_forward_collision_254,
    `PheroHash.Security.PH256Transcript.ideal_forward_second_preimage,
    `PheroHash.Security.PH256Transcript.ideal_forward_preimage_256,
    `PheroHash.Security.AdaptiveSampler.union_bound,
    `PheroHash.Security.PH256MixedTranscript.mixedPaths_valid,
    `PheroHash.Security.PH256MixedTranscript.ideal_mixed_collision_254,
    `PheroHash.Security.PH256MixedTranscript.ideal_mixed_second_preimage,
    `PheroHash.Security.PH256MixedTranscript.ideal_mixed_preimage_254,
    `PheroHash.Security.PH256Completions.complete_unique,
    `PheroHash.Security.PH256Completions.state_injective_surjective,
    `PheroHash.Security.PH256Completions.branch_completions,
    `PheroHash.Security.PH256Completions.consistent_branch,
    `PheroHash.Security.PH256CapacityBridge.actual_capacity_collision,
    `PheroHash.Security.PH256CapacityBridge.capacity_independent_collision,
    `PheroHash.Security.PH256CapacitySupport.row6_capacity_constant,
    `PheroHash.Security.PH256CapacitySupport.reduced_row6_hash_collision,
    `PheroHash.Security.PH256CapacitySupport.row6_second_constant,
    `PheroHash.Security.PH256CapacityEncoder.capacity_formula_sat,
    `PheroHash.Security.PH256CapacityEncoder.row6_anchor_certificate,
    `PheroHash.Security.PH256CapacityEncoder.actual_capacity_certificate,
    `PheroHash.Security.PH256CachedPrefix.cachedPrefix_eq,
    `PheroHash.Security.PH256Batched.lane_prefix,
    `PheroHash.Security.PH256Batched.actual_batch_slice_certificate,
    `PheroHash.Security.PH256CapacityPair.pair_formula_sat,
    `PheroHash.Security.PH256CapacityPair.actual_pair_certificate,
    `PheroHash.Security.PH256CapacityFingerprint.strictCheck_nodup,
    `PheroHash.Security.PH256CapacityFingerprint.actual_union_certificate,
    `PheroHash.Security.PH256CapacityTail.capacity_tail_iff,
    `PheroHash.Security.PH256CapacityTail.cutPrefix_witness,
    `PheroHash.Security.PH256CapacityTail.cut_certificate,
    `PheroHash.Security.FoldedCircuit.compile_witness,
    `PheroHash.Security.PH256Folded.foldedRound_witness,
    `PheroHash.Security.PH256Folded.foldedCut_witness,
    `PheroHash.Security.PH256FoldedPair.folded_formula_sat,
    `PheroHash.Security.PH256FoldedPair.folded_certificate,
    `PheroHash.Security.PH256FoldedDiff.diff_formula_sat,
    `PheroHash.Security.PH256FoldedDiff.row6_onebit_certificates,
    `PheroHash.Security.PH256FoldedDiff.actual_diff_certificate,
    `PheroHash.Security.PH256FoldedDiff.Mask.diff_formula_sat,
    `PheroHash.Security.PH256FoldedDiff.Mask.formula_perm,
    `PheroHash.Security.PH256CapacityPacking.fiber_packing,
    `PheroHash.Security.PH256CapacityPacking.row6_unordered_bound,
    `PheroHash.Security.PH256CapacityPacking.row6_uniform_pair_bound,
    `PheroHash.General.KappaGraph.edge_certificate,
    `PheroHash.General.KappaGraph.kappa16_injective,
    `PheroHash.General.PH256.permutation_injective,
    `PheroHash.Security.PH256Completions.actual_permutation_bijective,
    `PheroHash.General.PH256.message_collision,
    `PheroHash.Security.PH256WordModel.move_offsets,
    `PheroHash.Security.PH256WordModel.move_bit,
    `PheroHash.Security.PH256WordModel.unpack_permutation,
    `PheroHash.Security.PH256WordModel.unpack_absorbed,
    `PheroHash.Security.PH256WordModel.xof_refinement,
    `PheroHash.Security.PH256SecurityScope.finite_output_collision,
    `PheroHash.Security.PH256SecurityScope.rational_transfer,
    `PheroHash.Security.PH256SecurityScope.concrete_collision_quantitative,
    `PheroHash.Security.PH256SecurityScope.concrete_preimage_quantitative,
    `PheroHash.Security.PH256SecurityScope.constant_advice_wins,
    `PheroHash.Security.PH256SecurityScope.concrete_collision_conditional,
    `PheroHash.Security.PH256SecurityScope.concrete_second_preimage_conditional,
    `PheroHash.Security.PH256SecurityScope.concrete_preimage_conditional,
    `PheroHash.Security.PH256SecurityScope.seeded_concrete_collision_conditional,
    `PheroHash.Security.PH256SecurityScope.seeded_concrete_second_preimage_conditional,
    `PheroHash.Security.PH256SecurityScope.seeded_concrete_preimage_conditional,
    `PheroHash.Security.PH256WorkModel.Usage.combine_total,
    `PheroHash.Security.PH256WorkModel.fixed_instance_obstruction,
    `PheroHash.Security.PH256WorkModel.fixed_256_universal_false,
    `PheroHash.Security.PH256WorkModel.singleton_family_obstruction,
    `PheroHash.Security.PH256WorkModel.constant_family_obstruction,
    `PheroHash.Security.PH256WorkModel.actual_uniform_target_256,
    `PheroHash.Security.PH256WorkModel.seeded_uniform_target_256,
    `PheroHash.Security.PH256WorkModel.actual_second_preimage_conditional,
    `PheroHash.Security.PH256WorkModel.row6_second_range,
    `PheroHash.Research.ParameterizedSIS.collision_relation,
    `PheroHash.Research.ParameterizedSIS.relation_norm,
    `PheroHash.Research.ParameterizedSIS.preprocess_injective,
    `PheroHash.Research.ParameterizedSIS.preprocessCached_eq,
    `PheroHash.Research.ParameterizedSIS.ph_collision_relation,
    `PheroHash.Research.ParameterizedSIS.matrices_nd,
    `PheroHash.Research.ParameterizedSIS.matrices_complete,
    `PheroHash.Research.ParameterizedSIS.matrices_length,
    `PheroHash.Research.ParameterizedSIS.ph_uniform_key_reduction,
    `PheroHash.Research.HashTree.extract_complete,
    `PheroHash.Research.ParameterizedTree.digestBits_inj,
    `PheroHash.Research.ParameterizedTree.frame_inj,
    `PheroHash.Research.ParameterizedTree.hashBytesCached_eq,
    `PheroHash.Research.ParameterizedTree.liftBytePair_complete,
    `PheroHash.Research.ParameterizedGames.bytes_uniform_reduction,
    `PheroHash.Research.ParameterizedGames.bytes_seeded_reduction,
    `PheroHash.Research.ParameterizedGames.random_message_preimage_average,
    `PheroHash.Research.ParameterizedGames.random_message_second_preimage,
    `PheroHash.Research.ParameterizedRing.expand_dot,
    `PheroHash.Research.ParameterizedRing.expansion_relation,
    `PheroHash.Research.ParameterizedRing.ring_compression_reduction,
    `PheroHash.Research.ParameterizedRing.keys_length,
    `PheroHash.Research.ParameterizedRing.keys_nd,
    `PheroHash.Research.ParameterizedRing.ring_bytes_uniform_reduction,
    `PheroHash.Research.BalancedTree.leaves_balanced,
    `PheroHash.Research.BalancedTree.balanced_count,
    `PheroHash.Research.BalancedTree.balanced_height,
    `PheroHash.Research.BalancedTree.cachedBalanced_eq,
    `PheroHash.Research.BalancedTree.balanced_ring_uniform_reduction,
    `PheroHash.Research.BalancedTree.balanced_ring_random_preimage,
    `PheroHash.Research.BalancedTree.balanced_ring_random_second,
    `PheroHash.Research.FermatReduction.mul_correct,
    `PheroHash.Research.NTTFoundation.radixValue_correct,
    `PheroHash.Research.NTTFoundation.benchmark_roots,
    `PheroHash.Research.PublicSampling.join_split,
    `PheroHash.Research.PublicSampling.split_join,
    `PheroHash.Research.PublicSampling.outcomes_length,
    `PheroHash.Research.PublicSampling.accepted_count,
    `PheroHash.Research.PublicSampling.rejected_count,
    `PheroHash.Research.PublicSampling.mass_partition,
    `PheroHash.Research.PublicSampling.accepted_uniform,
    `PheroHash.Research.PublicSampling.accepted_vector_count,
    `PheroHash.Research.PublicSampling.vectorOutcomes_length,
    `PheroHash.Research.PublicSampling.rejection_bound,
    `PheroHash.Research.ConcreteSecurity.budgeted_ring_transfer,
    `PheroHash.Research.ConcreteSecurity.work_success_transfer,
    `PheroHash.Research.ConcreteSecurity.ring_256_conditional,
    `PheroHash.Research.ConcreteSecurity.meter_result,
    `PheroHash.Research.ConcreteSecurity.metered_bound,
    `PheroHash.Research.ConcreteSecurity.balanced_meter_bound,
    `PheroHash.Research.ModuleSIS.module_compression_collision,
    `PheroHash.Research.ModuleSIS.moduleKeys_length,
    `PheroHash.Research.ModuleSIS.moduleKeys_nd,
    `PheroHash.Research.ModuleSIS.chain_extract_complete,
    `PheroHash.Research.ModuleSIS.scan_trace_eq,
    `PheroHash.Research.ModuleSIS.cached_reduction_calls,
    `PheroHash.Research.ModuleSIS.profile_disjoint,
    `PheroHash.Research.ModuleSIS.profile_step_inj,
    `PheroHash.Research.ModuleSIS.profile_lift_tight,
    `PheroHash.Research.ModuleSIS.profile_lift_complete,
    `PheroHash.Research.ModuleSIS.profile_uniform_reduction,
    `PheroHash.Research.ModuleSIS.profile_random_preimage,
    `PheroHash.Research.ModuleSIS.profile_random_second,
    `PheroHash.Research.ModuleSIS.profile_budget_transfer,
    `PheroHash.Research.ModuleSIS.profile_256_conditional,
    `PheroHash.Research.ModuleSIS.profile_291_margin_conditional,
    `PheroHash.Research.ModuleSIS.profile_original_bound,
    `PheroHash.Research.ModuleSIS.profile_sizes]
  for name in targets do
    unless (← getEnv).contains name do
      throwError "Missing transcript theorem {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"Checked {targets.length} transcript theorems against the standard axiom allowlist"
