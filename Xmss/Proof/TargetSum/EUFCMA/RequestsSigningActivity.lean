import Xmss.Proof.TargetSum.EUFCMA.RequestsActivity
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! A nonempty signing transcript is paid for by the expected request count,
including requests that return no signature. -/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA.Requests
open Xmss.EUFCMA

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.Generic.Keygen Xmss.TargetSum.Signing Xmss.Generic.Signing CappedExecution Deciding

theorem signingCount_append_fragment (trace : CappedExecution.AttackerActionTrace)
    (input : (OracleWorld + SigningSpec).Domain) (answer : (OracleWorld + SigningSpec).Range input) :
    (trace ++ CappedExecution.attackerActionFragment input answer).toSigningLog.length =
      trace.toSigningLog.length + if IsSigningRequest input then 1 else 0 := by
  simp only [CappedExecution.AttackerActionTrace.toSigningLog_append, CappedExecution.attackerActionFragment_toSigningLog,
    List.length_append]
  rcases input with (sample | hashInput) | request <;> simp [IsSigningRequest, signingLogFragment]

theorem source_signingCount_step (publicKey : PublicKey) (secretKey : Generic.SecretKey)
    (input : (OracleWorld + SigningSpec).Domain) (state : CappedExecution.SourceTracedState)
    (result : (OracleWorld + SigningSpec).Range input × CappedExecution.SourceTracedState)
    (hresult : result ∈ support ((CappedExecution.sourceDirectTracedMappedAdversaryImpl publicKey secretKey input).run state)) :
    result.2.2.toSigningLog.length = state.2.toSigningLog.length +
      if IsSigningRequest input then 1 else 0 := by
  simp only [CappedExecution.sourceDirectTracedMappedAdversaryImpl, CappedExecution.actionTracedStateImpl, StateT.run_mk,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hresult
  obtain ⟨handled, _, rfl⟩ := hresult
  exact signingCount_append_fragment _ _ _

theorem source_signingActivity_probability_le (publicKey : PublicKey) (secretKey : Generic.SecretKey)
    {α : Type} (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec) :
    Pr{let result ← (simulateQ (CappedExecution.sourceDirectTracedMappedAdversaryImpl publicKey secretKey) computation).run (cache, [])}[0 < result.2.2.toSigningLog.length] ≤
      expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        IsSigningRequest computation cache := by
  have hcount := expectedStateCounter_eq_initial_add_queries (CappedExecution.sourceDirectTracedMappedAdversaryImpl publicKey secretKey)
    IsSigningRequest (fun state => state.2.toSigningLog.length)
    (source_signingCount_step publicKey secretKey) computation (cache, [])
  simp only [show CappedExecution.AttackerActionTrace.toSigningLog [] = [] from rfl,
    List.length_nil, Nat.cast_zero, zero_add] at hcount
  rw [expectedQueries_forget_trace] at hcount
  rw [← hcount, OracleComp.prEvent_eq_tsum_ite]
  apply tsum_le_tsum
  intro result
  beta_reduce
  split_ifs with hactive
  · apply le_mul_of_one_le_right'
    exact_mod_cast hactive
  · exact zero_le

theorem sourcePrefix_signingActivity_probability_le (adversary : Adversary)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView) :
    Pr{let result ← Deciding.sourcePrefixExecution adversary key}[0 < result.2.2.toSigningLog.length] ≤
      expectedSimulatedQueryCount
        (cappedUnloggedMappedAdversaryImpl key.publicKey (Keygen.materializePrecomputation key.cache key.secretKey))
        IsSigningRequest (adversary.main key.publicKey) key.cache := by
  have h := source_signingActivity_probability_le key.publicKey
    (Keygen.materializePrecomputation key.cache key.secretKey) (adversary.main key.publicKey) key.cache
  rw [← CappedExecution.cappedBothTracedMappedAdversaryImpl_actionProjection key.publicKey
    (Keygen.materializePrecomputation key.cache key.secretKey) (adversary.main key.publicKey)
    ((key.cache, []), []) [], prEvent_map] at h
  exact h

theorem sourcePrefixProgram_signingActivity_probability_le (adversary : Adversary) :
    Pr{let result ← Deciding.sourcePrefixProgram adversary}[0 < result.2.2.2.toSigningLog.length] ≤
      expectedSigningRequests adversary := by
  let credit := fun keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec =>
    expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
      IsSigningRequest (adversary.main keyResult.1.1) keyResult.2
  have hmean : (∑' key, Pr{let x ← CappedExecution.trajectoryProgrammedGlobalChainKeygen}[x = key] *
      credit (Keygen.materializeCachedKeyResult key.keyResult)) = expectedSigningRequests adversary := by
    calc
      _ = ∑' keyResult, Pr{let x ← ((fun key : CappedExecution.ProgrammedGlobalChainKeygenView =>
          Keygen.materializeCachedKeyResult key.keyResult) <$> CappedExecution.trajectoryProgrammedGlobalChainKeygen)}[x = keyResult] * credit keyResult := by
        rw [OracleComp.tsum_prEvent_map_mul]
      _ = _ := by
        unfold expectedSigningRequests
        refine tsum_congr fun keyResult => ?_
        rw [CappedExecution.evalDist_materializedTrajectoryGlobalChainKeygen_eq_cappedKeygen.prEvent_eq
          (· = keyResult)]
  unfold Deciding.sourcePrefixProgram
  rw [OracleComp.prEvent_bind_eq_tsum, ← hmean]
  refine tsum_le_tsum fun key => mul_le_mul' le_rfl ?_
  simp only [bind_pure_comp, prEvent_map, Function.comp_def]
  simpa only [credit, Keygen.materializeCachedKeyResult, CappedExecution.ProgrammedGlobalChainKeygenView.keyResult,
    Keygen.materializePrecomputation, Generic.Keygen.precomputedSecretKey] using sourcePrefix_signingActivity_probability_le adversary key

/-- info: 'Xmss.TargetSum.EUFCMA.Requests.sourcePrefixProgram_signingActivity_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sourcePrefixProgram_signingActivity_probability_le

end Xmss.TargetSum.EUFCMA.Requests
