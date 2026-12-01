import Xmss.Proof.TargetSum.EUFCMA.FreshFirstLane
import Xmss.Proof.TargetSum.EUFCMA.PhaseAcceptance
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! The fresh-prefix acceptance bound retains the expected encoding-query count,
so structural queries and signing requests do not consume this allowance. -/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA
open Xmss.EUFCMA

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.Generic.Keygen Xmss.TargetSum.Signing Xmss.Generic.Signing CappedExecution Deciding

theorem sourcePrefix_freshAccepted_probability_le_expected (adversary : Adversary)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView)
    (hkey : key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen) :
    Pr{let x ← Deciding.sourcePrefixExecution adversary key}[(SourcePrefixFreshAccepted key) x] ≤
      TargetSum.acceptanceProbability * expectedSimulatedQueryCount
        (cappedUnloggedMappedAdversaryImpl key.publicKey (Keygen.materializePrecomputation key.cache key.secretKey))
        (Direct.IsDirectEncodingQuery key.secretKey.parameter) (adversary.main key.publicKey) key.cache := by
  have hbound := probEvent_freshAccepted_le_expected_directEncoding key.publicKey
    (Keygen.materializePrecomputation key.cache key.secretKey) (adversary.main key.publicKey) (key.cache, [])
    (by
      rw [Keygen.materializePrecomputation_parameter]
      exact no_freshAcceptedEncoding_of_no_encodingInputs _ _ _
        (Keygen.keygen_cache_none_encodingInput key.keyResult
          (CappedExecution.trajectoryProgrammedGlobalChainKeygen_support_keyResult key hkey)))
  rw [expected_directEncoding_forget_trace, Keygen.materializePrecomputation_parameter] at hbound
  rw [← CappedExecution.cappedBothTracedMappedAdversaryImpl_actionProjection key.publicKey
    (Keygen.materializePrecomputation key.cache key.secretKey)
    (adversary.main key.publicKey) ((key.cache, []), []) [], prEvent_map] at hbound
  apply le_trans _ hbound
  refine prEvent_mono _ _ _ ?_
  rintro result ⟨hfresh, encoding, hdecode⟩
  exact hasFreshAcceptedEncoding_of_decode key.secretKey.parameter
    (result.2.1.1.1, result.2.2) result.1 encoding hfresh hdecode

theorem sourcePrefixProgram_freshAccepted_probability_le_expected (adversary : Adversary) :
    Pr{let result ← Deciding.sourcePrefixProgram adversary}[SourcePrefixFreshAccepted result.1 result.2] ≤
      TargetSum.acceptanceProbability * Direct.expectedDirectEncodingQueries adversary := by
  let credit := fun keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec =>
    expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
      (Direct.IsDirectEncodingQuery keyResult.1.2.parameter) (adversary.main keyResult.1.1) keyResult.2
  have hmean : (∑' key, Pr{let x ← CappedExecution.trajectoryProgrammedGlobalChainKeygen}[x = key] *
      credit (Keygen.materializeCachedKeyResult key.keyResult)) = Direct.expectedDirectEncodingQueries adversary := by
    calc
      _ = ∑' keyResult, Pr{let x ← ((fun key : CappedExecution.ProgrammedGlobalChainKeygenView =>
          Keygen.materializeCachedKeyResult key.keyResult) <$> CappedExecution.trajectoryProgrammedGlobalChainKeygen)}[x = keyResult] * credit keyResult := by
        rw [OracleComp.tsum_prEvent_map_mul]
      _ = _ := by
        unfold Direct.expectedDirectEncodingQueries
        apply tsum_congr
        intro keyResult
        rw [CappedExecution.evalDist_materializedTrajectoryGlobalChainKeygen_eq_cappedKeygen.prEvent_eq
          (· = keyResult)]
  unfold Deciding.sourcePrefixProgram
  rw [OracleComp.prEvent_bind_eq_tsum, ← hmean, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro key
  beta_reduce
  by_cases hkey : key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen
  · simp only [bind_pure_comp, prEvent_map, Function.comp_def]
    simpa only [credit, Keygen.materializeCachedKeyResult_publicKey,
      Keygen.materializeCachedKeyResult_secretKey, Keygen.materializeCachedKeyResult_cache,
      CappedExecution.ProgrammedGlobalChainKeygenView.keyResult, Keygen.materializePrecomputation_parameter,
      mul_comm, mul_left_comm, mul_assoc] using mul_le_mul'
      (le_refl (Pr{let x ← CappedExecution.trajectoryProgrammedGlobalChainKeygen}[x = key]))
      (sourcePrefix_freshAccepted_probability_le_expected adversary key hkey)
  · rw [(prEvent_eq_zero_of_not_mem_support _) hkey, zero_mul, zero_mul, mul_zero]

theorem freshPrefixFirstLane_probability_le_expected (adversary : Adversary) (D : ℕ)
    (hD : Direct.IsDirectQueryBound adversary D) :
    Pr{let result ← Deciding.sourcePrefixProgram adversary}[FreshPrefixFirstLaneEvent result.1 result.2] ≤
      (D : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
        (TargetSum.acceptanceProbability * Direct.expectedDirectEncodingQueries adversary) /
          ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
  apply (accepted_event_probability_le_of_relTriple
    (source := Deciding.sourcePrefixProgram adversary)
    (target := Deciding.coupledFirstLaneProgram (Deciding.publicPrefixExecution adversary))
    (fun result => FreshPrefixFirstLaneEvent result.1 result.2)
    (fun result => SourcePrefixFreshAccepted result.1 result.2)
    CoupledPrefixFreshAccepted (CoupledFreshProbedHit D)
    (((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) ((D : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞))
    (by norm_num [digestBits])
    (freshPrefix_acceptance_coupling adversary D hD) (coupledFreshProbedHit_probability_le adversary D)).trans
  apply add_le_add le_rfl
  simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul'
    (le_refl (((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹))
    (sourcePrefixProgram_freshAccepted_probability_le_expected adversary)

/-- info: 'Xmss.TargetSum.EUFCMA.freshPrefixFirstLane_probability_le_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms freshPrefixFirstLane_probability_le_expected

end Xmss.TargetSum.EUFCMA
