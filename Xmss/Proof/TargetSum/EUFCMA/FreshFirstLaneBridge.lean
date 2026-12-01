import Xmss.Proof.TargetSum.EUFCMA.FreshFirstLane
import Xmss.Proof.TargetSum.EUFCMA.DecidingAssembly
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Retain standard freshness in the first lane and transfer the full winning
event to the fresh, accepted adversary prefix. -/

open OracleComp OracleSpec ENNReal

namespace Xmss.TargetSum.EUFCMA
open Xmss.EUFCMA

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.TargetSum.Signing CappedExecution Deciding

def WinningFreshFirstLane (result : Generic.CappedEncodingTraceExecution) : Prop :=
  standardWon result.1 = true ∧ Generic.Deciding.WinningDecidingFirstLaneBadEventOccurs result

def SourceWinningFreshFirstLane (result : Generic.CappedExecution.SourceGlobalExactTracedProgramResult) : Prop :=
  WinningFreshFirstLane (Generic.CappedExecution.cappedBothEncodingProjection (Generic.CappedExecution.sourceGlobalExactProgramResult result))

theorem freshFirstLane_probability_eq_source (adversary : Generic.Adversary) :
    Pr{let x ← Generic.cappedDetailedGameWithEncodingTrace adversary}[WinningFreshFirstLane x] =
      Pr{let x ← Generic.CappedExecution.sourceGlobalExactTracedProgram adversary}[SourceWinningFreshFirstLane x] := by
  calc
    _ = Pr{let x ← Generic.CappedExecution.cappedDetailedGameWithKeygenCacheAndBothTraces adversary}[(WinningFreshFirstLane ∘ Generic.CappedExecution.cappedBothEncodingProjection) x] := by
      rw [← Generic.CappedExecution.cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq
        adversary, prEvent_map]
      rfl
    _ = Pr{let x ← Generic.CappedExecution.sourceGlobalExactProgramResult <$> Generic.CappedExecution.sourceGlobalExactTracedProgram adversary}[(WinningFreshFirstLane ∘ Generic.CappedExecution.cappedBothEncodingProjection) x] :=
      (Generic.CappedExecution.evalDist_sourceGlobalExact_eq_cappedBothTraces adversary).symm.prEvent_eq _
    _ = _ := by rw [prEvent_map]; rfl

theorem sourceWinningFreshFirstLane_implies_prefix (adversary : Generic.Adversary)
    (key : Generic.CappedExecution.ProgrammedGlobalChainKeygenView) (hkey : key ∈ support Generic.CappedExecution.trajectoryProgrammedGlobalChainKeygen)
    (prefixResult : Generic.Forgery × Generic.CappedExecution.SourceExactTracedState)
    (hprefix : prefixResult ∈ support (Generic.Deciding.sourcePrefixExecution adversary key))
    (hcached : prefixResult.2.1.1.1 (Generic.CacheView.encodingInput key.secretKey.parameter
      prefixResult.1.epoch (prefixResult.1.message, prefixResult.1.signature.randomness)) ≠ none)
    (execution : (Generic.Forgery × Bool) × Generic.CappedExecution.SourceExactTracedState)
    (hfinish : execution ∈ support (Generic.Deciding.sourcePrefixFinish key prefixResult))
    (hevent : SourceWinningFreshFirstLane (key, execution)) : FreshPrefixFirstLaneEvent key prefixResult := by
  have haccepted := sourceFirstLaneEvent_implies_acceptedPrefixEvent adversary key hkey prefixResult hprefix
    hcached execution hfinish hevent.2
  refine ⟨haccepted.1, ?_, (Option.isSome_iff_exists.mp haccepted.2).imp fun _ hdecode =>
    Generic.CacheView.decodeDigest_of_decodedEncoding hdecode⟩
  have hlogs := Generic.CappedExecution.cappedBothTracedMappedAdversaryImpl_logs_eq key.publicKey
    (Generic.Keygen.materializePrecomputation key.cache key.secretKey) (adversary.main key.publicKey)
    ((((key.cache, []), []), [])) prefixResult rfl hprefix
  rw [Generic.Deciding.sourcePrefixFinish, support_map] at hfinish
  obtain ⟨verified, _, rfl⟩ := hfinish
  have hwin := (standardWon_eq_true_iff _).mp hevent.1
  simpa only [Generic.CappedExecution.cappedBothEncodingProjection, Generic.CappedExecution.sourceGlobalExactProgramResult,
    Generic.CappedExecution.sourceGlobalExactExecutionResult, hlogs] using hwin.2.1

theorem freshFirstLane_probability_le_prefix_of_cached (adversary : Generic.Adversary)
    (hcached : ∀ key ∈ support Generic.CappedExecution.trajectoryProgrammedGlobalChainKeygen,
      ∀ prefixResult ∈ support (Generic.Deciding.sourcePrefixExecution adversary key),
        prefixResult.2.1.1.1 (Generic.CacheView.encodingInput key.secretKey.parameter
          prefixResult.1.epoch (prefixResult.1.message, prefixResult.1.signature.randomness)) ≠ none) :
    Pr{let x ← Generic.cappedDetailedGameWithEncodingTrace adversary}[WinningFreshFirstLane x] ≤
      Pr{let result ← Generic.Deciding.sourcePrefixProgram adversary}[FreshPrefixFirstLaneEvent result.1 result.2] := by
  rw [freshFirstLane_probability_eq_source, Generic.Deciding.sourceProgram_eq_prefix_finish]
  refine prEvent_bind_le_prEvent_of_support _ _
    (fun result : Generic.CappedExecution.ProgrammedGlobalChainKeygenView ×
        (Generic.Forgery × Generic.CappedExecution.SourceExactTracedState) =>
      FreshPrefixFirstLaneEvent result.1 result.2)
    _ fun prefixPair hprefixPair hnone => ?_
  unfold Generic.Deciding.sourcePrefixProgram at hprefixPair
  rw [mem_support_bind_iff] at hprefixPair
  obtain ⟨key, hkey, hprefixPair⟩ := hprefixPair
  rw [mem_support_bind_iff] at hprefixPair
  obtain ⟨prefixResult, hprefix, hpure⟩ := hprefixPair
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst prefixPair
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun finalResult hfinal hevent => ?_
  rw [mem_support_bind_iff] at hfinal
  obtain ⟨execution, hfinish, hpure⟩ := hfinal
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst finalResult
  exact hnone (sourceWinningFreshFirstLane_implies_prefix adversary key hkey prefixResult hprefix
    (hcached key hkey prefixResult hprefix) execution hfinish hevent)

theorem freshFirstLane_withForgedEncodingQuery_probability_le
    (adversary : Generic.Adversary) (D : ℕ) (hD : Generic.Direct.IsDirectQueryBound adversary D) :
    Pr{let x ← Generic.cappedDetailedGameWithEncodingTrace (Generic.Direct.withForgedEncodingQuery adversary)}[WinningFreshFirstLane x] ≤
      ((D + 1 : ℕ) : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
        (TargetSum.acceptanceProbability * ((D + 1 : ℕ) : ℝ≥0∞)) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) :=
  (freshFirstLane_probability_le_prefix_of_cached (Generic.Direct.withForgedEncodingQuery adversary)
    (Generic.Deciding.sourcePrefixExecution_withForgedEncodingQuery_cached adversary)).trans
      (freshPrefixFirstLane_probability_le (Generic.Direct.withForgedEncodingQuery adversary) (D + 1)
        (Generic.Direct.withForgedEncodingQuery_isDirectQueryBound adversary D hD))

theorem forgeAdvantage_le_fresh_deciding_lanes (adversary : Generic.Adversary) :
    forgeAdvantage Generic.precomputedScheme adversary ≤
      Pr{let x ← Generic.cappedDetailedGameWithEncodingTrace adversary}[WinningFreshFirstLane x] +
        (Pr{let x ← Generic.cappedDetailedGameWithEncodingTrace adversary}[Generic.WinningEncodingPrehitOccurs x] +
          Pr{let execution ← Generic.detailedGameWithCache Generic.precomputedScheme adversary}[standardWon execution.1 = true ∧
            ¬ Generic.OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
            ¬ Generic.Deciding.DecidingChainValueRevealed execution.2 execution.1]) := by
  rw [forgeAdvantage_eq_detailedGameWithCache,
    ← Generic.cappedDetailedGameWithEncodingTrace_cache_projection, prEvent_map, prEvent_map]
  calc
    _ ≤ Pr{let execution ← Generic.cappedDetailedGameWithEncodingTrace adversary}[WinningFreshFirstLane execution ∨
            (Generic.WinningEncodingPrehitOccurs execution ∨
              (standardWon execution.1 = true ∧ ¬ Generic.OutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
                ¬ Generic.Deciding.DecidingChainValueRevealed execution.2.1.1 execution.1))] := by
      refine prEvent_mono _ _ _ fun execution hwin => ?_
      have hstrong := strongWon_of_standardWon execution.1 hwin
      by_cases hprehit : Generic.WinningEncodingPrehitOccurs execution
      · exact Or.inr (Or.inl hprehit)
      by_cases hencoding : Generic.OutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding
      · exact Or.inl ⟨hwin, Or.inl ⟨⟨hstrong, hencoding⟩, hprehit⟩⟩
      by_cases hrevealed : Generic.Deciding.DecidingChainValueRevealed execution.2.1.1 execution.1
      · exact Or.inl ⟨hwin, Or.inr ⟨hstrong, hrevealed⟩⟩
      · exact Or.inr (Or.inr ⟨hwin, hencoding, hrevealed⟩)
    _ ≤ _ := by
      apply (prEvent_or_le _ WinningFreshFirstLane _).trans
      exact add_le_add le_rfl (prEvent_or_le _ Generic.WinningEncodingPrehitOccurs _)

/-- info: 'Xmss.TargetSum.EUFCMA.freshFirstLane_withForgedEncodingQuery_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms freshFirstLane_withForgedEncodingQuery_probability_le

end Xmss.TargetSum.EUFCMA
