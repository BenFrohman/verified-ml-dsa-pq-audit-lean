import PQAudit.Params
import PQAudit.Decompose
import PQAudit.NTT
import PQAudit.Protocol
import PQAudit.Semantics

-- Params (14 theorems)
#print axioms PQAudit.powMod_mod_base
#print axioms PQAudit.powMod_lt
#print axioms PQAudit.powMod_mod
#print axioms PQAudit.powMod_add
#print axioms PQAudit.powMod_mul
#print axioms PQAudit.q_eq_formula
#print axioms PQAudit.q_pos
#print axioms PQAudit.zeta_pow_256
#print axioms PQAudit.zeta_pow_512
#print axioms PQAudit.zeta_primitive_512
#print axioms PQAudit.inv256_mul_eq_one
#print axioms PQAudit.invZeta_mul_eq_one
#print axioms PQAudit.inv2_mul_eq_one
#print axioms PQAudit.mldsa44_sound
#print axioms PQAudit.mldsa65_sound
#print axioms PQAudit.mldsa87_sound
#print axioms PQAudit.all_official_params_sound

-- Decompose (10 theorems)
#print axioms PQAudit.modPlusMinus_bounds
#print axioms PQAudit.modPlusMinus_congr
#print axioms PQAudit.power2Round_reconstruct
#print axioms PQAudit.power2Round_r0_bounds
#print axioms PQAudit.power2Round_unique
#print axioms PQAudit.decompose_reconstruct
#print axioms PQAudit.decompose_bounds
#print axioms PQAudit.useHint_makeHint_sound
#print axioms PQAudit.useHint_makeHint_fails_above_gamma2
#print axioms PQAudit.highBits_sub_eq_of_lowBits_bound

-- NTT (13 theorems)
#print axioms PQAudit.modQ_idem
#print axioms PQAudit.butterfly_inv_left
#print axioms PQAudit.butterfly_inv_right
#print axioms PQAudit.butterfly_roundtrip
#print axioms PQAudit.ntt_layer_roundtrip
#print axioms PQAudit.negacyclic_eval_root
#print axioms PQAudit.geom_sum_telescoping
#print axioms PQAudit.root_orthogonality_sum
#print axioms PQAudit.evalPolyMod_map_modQ
#print axioms PQAudit.evalPolyMod_modQ
#print axioms PQAudit.evalPolyMod_add
#print axioms PQAudit.evalPolyMod_scale
#print axioms PQAudit.evalPolyMod_mul
#print axioms PQAudit.evalPolyMod_ideal_vanishes

-- Protocol (16 theorems)
#print axioms PQAudit.nonce_reuse_key_recovery
#print axioms PQAudit.nonce_reuse_ntt_vector_recovery
#print axioms PQAudit.hint_weight_overflow_rejected
#print axioms PQAudit.unvalidated_hint_breaks_soundness_all_params
#print axioms PQAudit.encodeMode_injective
#print axioms PQAudit.encodeField_append_injective
#print axioms PQAudit.encodeTranscript_injective
#print axioms PQAudit.domain_separation_non_collision
#print axioms PQAudit.downgrade_rejected_under_hybrid_policy
#print axioms PQAudit.replay_epoch_rejected
#print axioms PQAudit.replay_nonce_rejected
#print axioms PQAudit.state_epoch_strictly_increases
#print axioms PQAudit.replayed_transcript_always_rejected
#print axioms PQAudit.hybrid_survives_classical_compromise
#print axioms PQAudit.hybrid_survives_pq_compromise
#print axioms PQAudit.hybrid_combiner_secrecy

-- Semantics (3 theorems)
#print axioms PQAudit.formal_claim_proved
#print axioms PQAudit.intended_correspondence
#print axioms PQAudit.paper_claim_proved
