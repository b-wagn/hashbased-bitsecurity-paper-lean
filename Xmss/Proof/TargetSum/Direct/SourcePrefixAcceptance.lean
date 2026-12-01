import Xmss.Proof.TargetSum.Direct.SourceSignerQueries
import Xmss.Proof.TargetSum.Direct.LimitedPrefixProbability
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Accepted encodings in the counted source prefix are charged to reference encoding
queries and signer hashes, with the original key-generation distribution. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false

open Xmss.Generic

namespace Xmss.TargetSum.CappedExecution

theorem countedSource_cache_projection {α : Type} (publicKey : PublicKey) (secretKey : Generic.SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α) (state : CountedSourceState) :
    (fun result => (result.1, result.2.counts.cache)) <$>
      (simulateQ (countedSourceImpl secretKey) computation).run state =
        (simulateQ (cappedUnloggedMappedAdversaryImpl publicKey secretKey) computation).run state.counts.cache :=
  map_run_simulateQ_eq_of_query_map_eq (countedSourceImpl secretKey)
    (cappedUnloggedMappedAdversaryImpl publicKey secretKey) (fun state => state.counts.cache)
    (countedSourceImpl_cache_projection publicKey secretKey) computation state

theorem countedSource_accepted_probability_le {α : Type} (publicKey : PublicKey) (secretKey : Generic.SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec)
    (hcache : ¬HasAcceptedEncoding secretKey.parameter cache) :
    Pr{let result ← (simulateQ (countedSourceImpl secretKey) computation).run (CountedSourceState.initial cache)}[HasAcceptedEncoding secretKey.parameter result.2.counts.cache] ≤
      TargetSum.acceptanceProbability *
        (expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
          (Direct.IsDirectEncodingQuery secretKey.parameter) computation cache +
          ∑' result, Pr{let x ← ((simulateQ (countedSourceImpl secretKey) computation).run
            (CountedSourceState.initial cache))}[x = result] * (result.2.counts.signing : ℝ≥0∞)) := by
  have hproject := countedSource_cache_projection publicKey secretKey computation (CountedSourceState.initial cache)
  have hprob := congrArg (fun run => Pr{let result ← run}[HasAcceptedEncoding secretKey.parameter result.2]) hproject
  rw [prEvent_map, CappedEncodingMonitor.cappedUnloggedMappedAdversary_simulateQ_run_eq_source] at hprob
  simp only [Function.comp_def, CountedSourceState.initial] at hprob
  apply le_of_eq_of_le hprob
  apply (probEvent_hasAcceptedEncoding_le_expectedQueries secretKey.parameter _ cache hcache).trans
  apply mul_le_mul' le_rfl
  have h := countedSource_expected_selected_le publicKey secretKey
    (CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter)
    (fun input h => by cases input with
      | inl input => exact h.elim
      | inr input => simp only [IsHashQuery]) computation cache
  have hpred : Direct.IsDirectWorldQuery (CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter) =
      Direct.IsDirectEncodingQuery secretKey.parameter := by
    funext input
    rcases input with (uniform | input) | request <;> rfl
  apply h.trans
  apply add_le_add _ le_rfl
  apply expectedSimulatedQueryCount_mono
  intro input hinput
  simpa only [hpred] using hinput

end Xmss.TargetSum.CappedExecution

namespace Xmss.TargetSum.Deciding

open CappedExecution

noncomputable def sourceCountedPrefixExecution (adversary : Adversary) (key : CappedExecution.ProgrammedGlobalChainKeygenView) :
    ProbComp (Forgery × CountedSourceState) :=
  (simulateQ (countedSourceImpl (Keygen.materializePrecomputation key.cache key.secretKey))
    (adversary.main key.publicKey)).run (CountedSourceState.initial key.cache)

noncomputable def sourceCountedPrefixProgram (adversary : Adversary) :
    ProbComp (CappedExecution.ProgrammedGlobalChainKeygenView × (Forgery × CountedSourceState)) := do
  let key ← CappedExecution.trajectoryProgrammedGlobalChainKeygen
  let result ← sourceCountedPrefixExecution adversary key
  pure (key, result)

def SourceCountedPrefixAccepted (result : CappedExecution.ProgrammedGlobalChainKeygenView × (Forgery × CountedSourceState)) : Prop :=
  HasAcceptedEncoding result.1.secretKey.parameter result.2.2.counts.cache

theorem sourceCountedPrefix_accepted_probability_le (adversary : Adversary) :
    Pr{let x ← sourceCountedPrefixProgram adversary}[SourceCountedPrefixAccepted x] ≤
      TargetSum.acceptanceProbability *
        (Direct.expectedDirectEncodingQueries adversary + Direct.expectedSourceSignerHashes adversary) := by
  let credit := fun keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec =>
    expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
      (Direct.IsDirectEncodingQuery keyResult.1.2.parameter) (adversary.main keyResult.1.1) keyResult.2 +
      ∑' result, Pr{let x ← ((simulateQ (countedSourceImpl keyResult.1.2) (adversary.main keyResult.1.1)).run
        (CountedSourceState.initial keyResult.2))}[x = result] * (result.2.counts.signing : ℝ≥0∞)
  have hmean : (∑' key, Pr{let x ← CappedExecution.trajectoryProgrammedGlobalChainKeygen}[x = key] *
      credit (Keygen.materializeCachedKeyResult key.keyResult)) =
      Direct.expectedDirectEncodingQueries adversary + Direct.expectedSourceSignerHashes adversary := by
    calc
      _ = ∑' keyResult, Pr{let x ← ((fun key : CappedExecution.ProgrammedGlobalChainKeygenView =>
          Keygen.materializeCachedKeyResult key.keyResult) <$> CappedExecution.trajectoryProgrammedGlobalChainKeygen)}[x = keyResult] *
          credit keyResult := by rw [OracleComp.tsum_prEvent_map_mul]
      _ = ∑' keyResult, Pr{let x ← (simulateQ romImpl precomputedScheme.keygen).run ∅}[x = keyResult] * credit keyResult := by
        apply tsum_congr
        intro keyResult
        rw [CappedExecution.evalDist_materializedTrajectoryGlobalChainKeygen_eq_cappedKeygen.prEvent_eq
          (· = keyResult)]
      _ = _ := by
        simp only [credit, mul_add, tsum_add]
        rfl
  unfold sourceCountedPrefixProgram
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' key, Pr{let x ← CappedExecution.trajectoryProgrammedGlobalChainKeygen}[x = key] *
        (TargetSum.acceptanceProbability * credit (Keygen.materializeCachedKeyResult key.keyResult)) := by
      apply tsum_le_tsum
      intro key
      beta_reduce
      by_cases hkey : key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen
      · apply mul_le_mul' le_rfl
        simp only [bind_pure_comp, prEvent_map, Function.comp_def, SourceCountedPrefixAccepted,
          sourceCountedPrefixExecution, credit, Keygen.materializeCachedKeyResult_publicKey,
          Keygen.materializeCachedKeyResult_secretKey, Keygen.materializeCachedKeyResult_cache,
          CappedExecution.ProgrammedGlobalChainKeygenView.keyResult, Keygen.materializePrecomputation_parameter]
        rw [← Keygen.materializePrecomputation_parameter key.cache key.secretKey]
        apply countedSource_accepted_probability_le key.publicKey
          (Keygen.materializePrecomputation key.cache key.secretKey) (adversary.main key.publicKey) key.cache
        apply Keygen.precomputedKeygen_no_acceptedEncoding (Keygen.materializeCachedKeyResult key.keyResult)
        have hsupport := OracleComp.support_eq_of_evalDistEq
          CappedExecution.evalDist_materializedTrajectoryGlobalChainKeygen_eq_cappedKeygen
        rw [support_map] at hsupport
        exact (Set.ext_iff.mp hsupport _).mp ⟨key, hkey, rfl⟩
      · rw [(prEvent_eq_zero_of_not_mem_support _) hkey, zero_mul, zero_mul]
    _ = _ := by
      simp_rw [mul_left_comm _ TargetSum.acceptanceProbability]
      rw [ENNReal.tsum_mul_left, hmean]

/-- info: 'Xmss.TargetSum.Deciding.sourceCountedPrefix_accepted_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sourceCountedPrefix_accepted_probability_le

end Xmss.TargetSum.Deciding
