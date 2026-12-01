import Xmss.Proof.Generic.Direct.ZeroHashPrefix
import Xmss.Proof.Generic.Direct.DecidingFirstLaneBridge

/-! Express the ordinary game as the exact traced prefix followed by ordinary verification. -/

open OracleComp OracleSpec ENNReal

namespace Xmss.Generic.Deciding

variable [Code]

open CappedExecution

noncomputable def sourcePrefixVerification (before : SourcePrefixResult) :
    ProbComp (GameOutcome × QueryCache HashSpec) :=
  (simulateQ romImpl (verificationPhase before.1.publicKey
    (Keygen.materializePrecomputation before.1.cache before.1.secretKey)
    (before.2.1, before.2.2.2.toSigningLog))).run before.2.2.1.1.1

theorem sourcePrefixProgram_support (adversary : Adversary) (before : SourcePrefixResult)
    (hbefore : before ∈ support (sourcePrefixProgram adversary)) :
    before.1 ∈ support trajectoryProgrammedGlobalChainKeygen ∧
      before.2 ∈ support (sourcePrefixExecution adversary before.1) := by
  simp only [sourcePrefixProgram, mem_support_bind_iff, mem_support_pure_iff] at hbefore
  obtain ⟨key, hkey, result, hresult, heq⟩ := hbefore
  cases heq
  exact ⟨hkey, hresult⟩

theorem probEvent_game_eq_source_prefix (adversary : Adversary)
    (event : GameOutcome × QueryCache HashSpec → Prop) :
    Pr{let x ← detailedGameWithCache precomputedScheme adversary}[event x] =
      ∑' before, Pr{let x ← sourcePrefixProgram adversary}[x = before] *
        Pr{let x ← sourcePrefixVerification before}[event x] := by
  let project : SourceGlobalExactTracedProgramResult → GameOutcome × QueryCache HashSpec :=
    fun result => let execution := cappedBothEncodingProjection (sourceGlobalExactProgramResult result)
      (execution.1, execution.2.1.1)
  have hprob : Pr{let x ← detailedGameWithCache precomputedScheme adversary}[event x] =
      Pr{let x ← sourceGlobalExactTracedProgram adversary}[(event ∘ project) x] := by
    calc
      _ = Pr{let result ← cappedDetailedGameWithEncodingTrace adversary}[event (result.1, result.2.1.1)] := by
        rw [← cappedDetailedGameWithEncodingTrace_cache_projection, prEvent_map]
      _ = Pr{let x ← cappedDetailedGameWithKeygenCacheAndBothTraces adversary}[((fun result : CappedEncodingTraceExecution => event (result.1, result.2.1.1)) ∘
          cappedBothEncodingProjection) x] := by
        rw [← cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq, prEvent_map]
        rfl
      _ = Pr{let x ← sourceGlobalExactProgramResult <$> sourceGlobalExactTracedProgram adversary}[((fun result : CappedEncodingTraceExecution => event (result.1, result.2.1.1)) ∘
          cappedBothEncodingProjection) x] :=
        probEvent_eq_of_evalDist_eq _ (evalDist_sourceGlobalExact_eq_cappedBothTraces adversary).symm
      _ = _ := by rw [prEvent_map]; rfl
  rw [hprob, sourceProgram_eq_prefix_finish, OracleComp.prEvent_bind_eq_tsum]
  apply tsum_congr
  intro before
  by_cases hbefore : before ∈ support (sourcePrefixProgram adversary)
  · obtain ⟨hkey, hprefix⟩ := sourcePrefixProgram_support adversary before hbefore
    have hlogs := cappedBothTracedMappedAdversaryImpl_logs_eq before.1.publicKey
      (Keygen.materializePrecomputation before.1.cache before.1.secretKey)
      (adversary.main before.1.publicKey) ((((before.1.cache, []), []), [])) before.2 rfl hprefix
    congr 1
    rw [bind_pure_comp, prEvent_map, sourcePrefixFinish, prEvent_map]
    unfold sourcePrefixVerification verificationPhase
    rw [simulateQ_bind, StateT.run_bind]
    simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, prEvent_map]
    refine prEvent_congr _ _ _ fun result => ?_
    simp only [Function.comp_def, project, cappedBothEncodingProjection,
      sourceGlobalExactProgramResult, sourceGlobalExactExecutionResult, hlogs]
  · simp [(prEvent_eq_zero_of_not_mem_support _) hbefore]

open Classical in
theorem probEvent_verificationPhase_log (publicKey : PublicKey) (secretKey : SecretKey)
    (before : Forgery × QueryLog SigningSpec) (cache : QueryCache HashSpec)
    (predicate : QueryLog SigningSpec → Prop) :
    Pr{let result ← (simulateQ romImpl (verificationPhase publicKey secretKey before)).run cache}[predicate result.1.signingLog] =
      if predicate before.2 then 1 else 0 := by
  unfold verificationPhase
  simp only [
    bind_pure_comp, simulateQ_map, StateT.run_map, prEvent_map, Function.comp_def]
  split_ifs with h
  · exact prEvent_const_of_lossless _ (OracleComp.prEvent_true_eq_one _) h
  · exact prEvent_const_of_not _ h

theorem probEvent_game_log_eq_source (adversary : Adversary)
    (predicate : QueryLog SigningSpec → Prop) :
    Pr{let result ← detailedGameWithCache precomputedScheme adversary}[predicate result.1.signingLog] =
      Pr{let before ← sourcePrefixProgram adversary}[predicate before.2.2.2.toSigningLog] := by
  classical
  rw [probEvent_game_eq_source_prefix, OracleComp.prEvent_eq_tsum_ite (sourcePrefixProgram adversary)]
  apply tsum_congr
  intro before
  rw [sourcePrefixVerification, probEvent_verificationPhase_log]
  split_ifs <;> simp

end Xmss.Generic.Deciding
