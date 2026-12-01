import Xmss.Proof.TargetSum.EUFCMA.RequestsStoppedSource
import Xmss.Proof.TargetSum.Direct.SourceEncodingActivity
import Xmss.Proof.TargetSum.Direct.LimitedAcceptanceCancellation
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.CacheDecode
import Xmss.Proof.TargetSum.EncodingProbability

/-! Cached fresh first-lane witnesses require a direct encoding query. A signing
request by itself does not make this event eligible for the extra terminal charge. -/

open OracleComp OracleSpec ENNReal
open scoped Classical

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA.Requests
open Xmss.EUFCMA

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.Generic.Keygen Xmss.TargetSum.Signing Xmss.Generic.Signing CappedExecution Deciding

noncomputable def encodingActive (parameter : PublicParameter) (trace : CappedExecution.AttackerActionTrace) : Bool :=
  decide (0 < CappedExecution.AttackerActionTrace.encodingInputCount parameter trace)

theorem encodingActive_implies_active (parameter : PublicParameter) (trace : CappedExecution.AttackerActionTrace)
    (h : encodingActive parameter trace = true) : traceActive parameter trace = true := by
  have hpositive : 0 < trace.encodingInputCount parameter := of_decide_eq_true h
  apply decide_eq_true
  change 0 < trace.encodingInputCount parameter + trace.toSigningLog.length
  omega

def SourcePrefixEncoded (result : CappedExecution.ProgrammedGlobalChainKeygenView × (Forgery × CappedExecution.SourceExactTracedState)) : Prop :=
  encodingActive result.1.secretKey.parameter result.2.2.2 = true

theorem sourcePrefixProgram_stopped_encodingActivity_eq (adversary : Adversary) (q : ℕ)
    (hbound : IsQueryBound adversary q) :
    Pr{let x ← Deciding.sourcePrefixProgram (stoppedAdversary q adversary)}[SourcePrefixEncoded x] =
      Pr{let x ← Deciding.sourcePrefixProgram adversary}[SourcePrefixEncoded x] := by
  unfold Deciding.sourcePrefixProgram
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
  apply tsum_congr
  intro key
  by_cases hkey : key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen
  · simp only [bind_pure_comp, prEvent_map, Function.comp_def, SourcePrefixEncoded]
    rw [sourcePrefix_stopped_event_eq adversary q hbound key hkey _
      (fun result h => encodingActive_implies_active _ _ h)]
  · rw [(prEvent_eq_zero_of_not_mem_support _) hkey, zero_mul, zero_mul]

theorem sourcePrefix_freshAccepted_encoded (adversary : Adversary)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView) (hkey : key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen)
    (result : Forgery × CappedExecution.SourceExactTracedState) (hresult : result ∈ support (Deciding.sourcePrefixExecution adversary key))
    (hfresh : SourcePrefixFreshAccepted key result) : encodingActive key.secretKey.parameter result.2.2 = true := by
  obtain ⟨encoding, hdecode⟩ := hfresh.2
  obtain ⟨output, houtput⟩ := TargetSum.encodingInput_cached_of_decode_some result.2.1.1.1 key.secretKey.parameter
    result.1.epoch result.1.message result.1.signature.randomness encoding hdecode
  exact decide_eq_true (sourcePrefix_fresh_encoding_cached_positive_count adversary key hkey result hresult hfresh.1
    (by rw [houtput]; simp))

theorem countedSource_encodingActivity_probability_le (publicKey : PublicKey) (secretKey : Generic.SecretKey)
    {α : Type} (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec) :
    Pr{let result ← (simulateQ (countedSourceImpl secretKey) computation).run (CountedSourceState.initial cache)}[encodingActive secretKey.parameter result.2.attackerTrace = true] ≤
      expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        (Direct.IsDirectEncodingQuery secretKey.parameter) computation cache := by
  rw [← countedSource_expectedEncoding_eq publicKey secretKey computation cache, OracleComp.prEvent_eq_tsum_ite]
  apply tsum_le_tsum
  intro result
  beta_reduce
  split_ifs with hactive
  · apply le_mul_of_one_le_right'
    have h : 0 < result.2.attackerTrace.encodingInputCount secretKey.parameter := of_decide_eq_true hactive
    exact_mod_cast h
  · exact zero_le

theorem sourcePrefixProgram_encodingActivity_probability_le (adversary : Adversary) :
    Pr{let x ← Deciding.sourcePrefixProgram adversary}[SourcePrefixEncoded x] ≤ Direct.expectedDirectEncodingQueries adversary := by
  rw [← sourceCountedPrefixProgram_source_projection, prEvent_map]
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
        rw [CappedExecution.evalDist_materializedTrajectoryGlobalChainKeygen_eq_cappedKeygen.prEvent_eq (· = keyResult)]
  unfold sourceCountedPrefixProgram
  rw [OracleComp.prEvent_bind_eq_tsum, ← hmean]
  apply tsum_le_tsum
  intro key
  beta_reduce
  apply mul_le_mul' le_rfl
  simp only [bind_pure_comp, prEvent_map, Function.comp_def, SourcePrefixEncoded]
  simpa only [credit, Keygen.materializeCachedKeyResult_publicKey,
    Keygen.materializeCachedKeyResult_secretKey, Keygen.materializeCachedKeyResult_cache,
    CappedExecution.ProgrammedGlobalChainKeygenView.keyResult, Keygen.materializePrecomputation_parameter,
    sourceCountedPrefixExecution, CountedSourceState.toSource]
    using countedSource_encodingActivity_probability_le key.publicKey
      (Keygen.materializePrecomputation key.cache key.secretKey) (adversary.main key.publicKey) key.cache

/-- info: 'Xmss.TargetSum.EUFCMA.Requests.sourcePrefixProgram_encodingActivity_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sourcePrefixProgram_encodingActivity_probability_le

end Xmss.TargetSum.EUFCMA.Requests
