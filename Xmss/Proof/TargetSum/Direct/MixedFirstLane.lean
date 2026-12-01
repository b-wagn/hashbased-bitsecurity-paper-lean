import Xmss.Proof.TargetSum.Direct.MixedEncodingProbability
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Transfer the actual first-lane event into the joint cached-or-fresh prefix
experiment. Only the separately paid fresh encoding collision remains outside it. -/

open OracleComp OracleSpec ENNReal
open scoped Classical

open Xmss.Generic

attribute [local irreducible] Xmss.TargetSum.decodeDigest

namespace Xmss.TargetSum.Deciding

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.Generic.Keygen Xmss.TargetSum.Signing Xmss.Generic.Signing CappedExecution Direct FirstLaneOracleSimulation

theorem sourcePrefix_forgedEncoding_eq_none_of_fresh
    (key : CappedExecution.ProgrammedGlobalChainKeygenView) (hkey : key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen)
    (prefixResult : Forgery × CappedExecution.SourceExactTracedState)
    (hfresh : SourcePrefixForgedEncodingFresh (key, prefixResult)) :
    Deciding.forgedEncoding prefixResult.2.1.1.1 key.secretKey.parameter prefixResult.1 = none := by
  have hparameter := CappedExecution.keygen_parameter_eq key.keyResult
    (CappedExecution.trajectoryProgrammedGlobalChainKeygen_support_keyResult key hkey)
  change key.publicKey.parameter = key.secretKey.parameter at hparameter
  change prefixResult.2.1.1.1 (CacheView.encodingInput key.publicKey.parameter prefixResult.1.epoch
    (prefixResult.1.message, prefixResult.1.signature.randomness)) = none at hfresh
  rw [hparameter] at hfresh
  simp only [Deciding.forgedEncoding, CacheView.decodedEncoding, hfresh]

theorem sourcePrefixFinish_fresh_revealed_probability_le_mixed (adversary : Adversary)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView) (hkey : key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen)
    (prefixResult : Forgery × CappedExecution.SourceExactTracedState)
    (hprefix : prefixResult ∈ support (Deciding.sourcePrefixExecution adversary key))
    (hfresh : SourcePrefixForgedEncodingFresh (key, prefixResult)) :
    Pr{let result ← Deciding.sourcePrefixFinish key prefixResult}[SourceWinningRevealedEvent (key, result)] ≤
      Pr{let output ← $ᵗ Digest}[MixedEncodingPrefixEvent key prefixResult
        (Code.decodeDigest (output))] := by
  rw [sourcePrefixFinish_eq_uniform_afterHash _ _ hfresh]
  refine prEvent_bind_le_prEvent_of_support _ _ _ _ fun output _ hnone => ?_
  by_cases hvalid : Code.ValidDigest (output)
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun result hresult hevent => ?_
    let accepted : TargetSum.AcceptedHashOutput := ⟨output, hvalid⟩
    apply hnone
    refine Or.inr ⟨sourcePrefix_forgedEncoding_eq_none_of_fresh key hkey prefixResult hfresh,
      TargetSum.acceptedHashEncoding accepted, TargetSum.acceptedHashEncoding_decode accepted, ?_⟩
    exact sourcePrefixFinishAfterHash_revealed_implies_prefixEvent adversary key hkey prefixResult hprefix
      accepted hfresh result hresult hevent
  · exact sourcePrefixFinishAfterHash_revealed_probability_eq_zero_of_invalid key prefixResult output hvalid

theorem sourcePrefixFinish_firstLane_probability_le_mixed_add_encoding (adversary : Adversary)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView) (hkey : key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen)
    (prefixResult : Forgery × CappedExecution.SourceExactTracedState)
    (hprefix : prefixResult ∈ support (Deciding.sourcePrefixExecution adversary key)) :
    Pr{let result ← Deciding.sourcePrefixFinish key prefixResult}[Deciding.SourceWinningDecidingFirstLaneEvent (key, result)] ≤
      Pr{let output ← $ᵗ Digest}[MixedEncodingPrefixEvent key prefixResult
        (Code.decodeDigest (output))] +
      Pr{let result ← Deciding.sourcePrefixFinish key prefixResult}[SourcePrefixForgedEncodingFresh (key, prefixResult) ∧
        SourceWinningEncodingEvent (key, result)] := by
  by_cases hfresh : SourcePrefixForgedEncodingFresh (key, prefixResult)
  · simp only [hfresh, true_and]
    have hsplit : Pr{let result ← Deciding.sourcePrefixFinish key prefixResult}[Deciding.SourceWinningDecidingFirstLaneEvent (key, result)] ≤
        Pr{let result ← Deciding.sourcePrefixFinish key prefixResult}[SourceWinningRevealedEvent (key, result)] +
        Pr{let result ← Deciding.sourcePrefixFinish key prefixResult}[SourceWinningEncodingEvent (key, result)] := by
      apply le_trans _ (prEvent_or_le _ _ _)
      refine prEvent_mono _ _ _ fun result hevent => ?_
      rcases hevent with hencoding | hrevealed
      · exact Or.inr hencoding.1
      · exact Or.inl hrevealed
    exact hsplit.trans (add_le_add
      (sourcePrefixFinish_fresh_revealed_probability_le_mixed adversary key hkey prefixResult hprefix hfresh) le_rfl)
  · simp only [hfresh, false_and, prEvent_false, add_zero]
    by_cases haccepted : AcceptedPrefixFirstLaneEvent key prefixResult
    · have htrue : Pr{let output ← $ᵗ Digest}[MixedEncodingPrefixEvent key prefixResult
          (Code.decodeDigest (output))] = 1 := by
        simp [MixedEncodingPrefixEvent, haccepted, -SampleableType.prEvent_uniformSample]
      rw [htrue]
      exact (prEvent_le_one _)
    · have hzero : Pr{let result ← Deciding.sourcePrefixFinish key prefixResult}[Deciding.SourceWinningDecidingFirstLaneEvent (key, result)] = 0 := by
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun result hresult hevent => ?_
        apply haccepted
        apply sourceFirstLaneEvent_implies_acceptedPrefixEvent adversary key hkey prefixResult hprefix _ result hresult hevent
        have hparameter := CappedExecution.keygen_parameter_eq key.keyResult
          (CappedExecution.trajectoryProgrammedGlobalChainKeygen_support_keyResult key hkey)
        change key.publicKey.parameter = key.secretKey.parameter at hparameter
        change prefixResult.2.1.1.1 (CacheView.encodingInput key.publicKey.parameter prefixResult.1.epoch
          (prefixResult.1.message, prefixResult.1.signature.randomness)) ≠ none at hfresh
        rw [hparameter] at hfresh
        exact hfresh
      rw [hzero]
      exact zero_le

theorem mixedEncodingPrefixProbability_eq_prefix (adversary : Adversary) :
    mixedEncodingPrefixProbability adversary =
      Pr{let pair ← (do
          let prefixPair ← Deciding.sourcePrefixProgram adversary
          let output ← ($ᵗ Digest)
          pure (prefixPair, output))}[MixedEncodingPrefixEvent pair.1.1 pair.1.2
        (Code.decodeDigest (pair.2))] := by
  unfold mixedEncodingPrefixProbability mixedEncodingPrefixProgram
  apply CappedExecution.probEvent_eq_of_evalDist_eq
  exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Digest) (Deciding.sourcePrefixProgram adversary)
    (fun output prefixPair => pure (prefixPair, output))

theorem decidingFirstLane_probability_le_mixed_add_encoding (adversary : Adversary) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[Deciding.WinningDecidingFirstLaneBadEventOccurs x] ≤
      mixedEncodingPrefixProbability adversary + freshSourceEncodingProbability adversary := by
  rw [Deciding.decidingFirstLane_probability_eq_source, Deciding.sourceProgram_eq_prefix_finish,
    mixedEncodingPrefixProbability_eq_prefix]
  unfold freshSourceEncodingProbability
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum, ← tsum_add]
  refine tsum_le_tsum fun pair => ?_
  simp only [bind_pure_comp, prEvent_map, Function.comp_def]
  rw [← mul_add]
  by_cases hpair : pair ∈ support (Deciding.sourcePrefixProgram adversary)
  · apply mul_le_mul' le_rfl
    unfold Deciding.sourcePrefixProgram at hpair
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpair
    obtain ⟨key, hkey, prefixResult, hprefix, rfl⟩ := hpair
    exact sourcePrefixFinish_firstLane_probability_le_mixed_add_encoding adversary key hkey prefixResult hprefix
  · rw [(prEvent_eq_zero_of_not_mem_support _) hpair, zero_mul, zero_mul]

theorem decidingFirstLane_probability_le_shared_prefix (adversary : Adversary) (limit : Nat)
    (hbudget : ∀ key ∈ support CappedExecution.trajectoryProgrammedGlobalChainKeygen,
      CountedSourceBudget (Keygen.materializePrecomputation key.cache key.secretKey)
        limit (adversary.main key.publicKey) (CountedSourceState.initial key.cache)) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[Deciding.WinningDecidingFirstLaneBadEventOccurs x] ≤
      (limit : ℝ≥0∞) / ((2 ^ digestBits : Nat) : ℝ≥0∞) +
        (TargetSum.acceptanceProbability *
          (2 * (Direct.expectedDirectEncodingQueries adversary + expectedSourceSignerHashes adversary) + 1)) /
            ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
  apply (decidingFirstLane_probability_le_mixed_add_encoding adversary).trans
  apply (add_le_add (mixedEncodingPrefixProbability_le adversary limit hbudget)
    (freshSourceEncodingProbability_le_source_credit adversary)).trans_eq
  simp only [div_eq_mul_inv]
  ring

/-- info: 'Xmss.TargetSum.Deciding.decidingFirstLane_probability_le_shared_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decidingFirstLane_probability_le_shared_prefix

end Xmss.TargetSum.Deciding
