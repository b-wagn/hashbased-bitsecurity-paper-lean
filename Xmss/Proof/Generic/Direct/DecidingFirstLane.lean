import Xmss.Proof.Generic.Direct.DecidingRevealed
import Xmss.Proof.Generic.Direct.DecidingSecondLane
import Xmss.Proof.Generic.CappedExactFirstLaneBound
import Xmss.Proof.Generic.Direct.Basic
import Xmss.Proof.Generic.Direct.Prehit

/-!
# The refined first-lane event

The hidden-value branch includes the winning condition. Without it, invalid transcripts with
repeated signing requests could reveal a value below an earlier signature's digit at no direct
query cost. This restriction preserves the transcript-validity premise of the existing coupling.
-/

open OracleComp OracleSpec ENNReal

namespace Xmss.Generic.Deciding

variable [Code]

def WinningDecidingFirstLaneBadEventOccurs (execution : CappedEncodingTraceExecution) : Prop :=
  (WinningOutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
      ¬ WinningEncodingPrehitOccurs execution) ∨
    (execution.1.won = true ∧ DecidingChainValueRevealed execution.2.1.1 execution.1)

theorem forgeAdvantage_le_deciding_lanes (adversary : Adversary) :
    forgeAdvantage precomputedScheme adversary ≤
      Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningDecidingFirstLaneBadEventOccurs x] +
        (Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningEncodingPrehitOccurs x] +
          Pr{let execution ← detailedGameWithCache precomputedScheme adversary}[execution.1.won = true ∧
            ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
            ¬ DecidingChainValueRevealed execution.2 execution.1]) := by
  rw [forgeAdvantage_eq_detailedGameWithCache,
    ← cappedDetailedGameWithEncodingTrace_cache_projection, prEvent_map, prEvent_map]
  calc
    _ ≤ Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[WinningDecidingFirstLaneBadEventOccurs execution ∨
            (WinningEncodingPrehitOccurs execution ∨
              (execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
                ¬ DecidingChainValueRevealed execution.2.1.1 execution.1))] := by
      refine prEvent_mono _ _ _ ?_
      intro execution hwin
      by_cases hprehit : WinningEncodingPrehitOccurs execution
      · exact Or.inr (Or.inl hprehit)
      by_cases hencoding : OutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding
      · exact Or.inl (Or.inl ⟨⟨hwin, hencoding⟩, hprehit⟩)
      by_cases hrevealed : DecidingChainValueRevealed execution.2.1.1 execution.1
      · exact Or.inl (Or.inr ⟨hwin, hrevealed⟩)
      · exact Or.inr (Or.inr ⟨hwin, hencoding, hrevealed⟩)
    _ ≤ Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningDecidingFirstLaneBadEventOccurs x] +
        (Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningEncodingPrehitOccurs x] +
          Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[execution.1.won = true ∧
            ¬ OutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
            ¬ DecidingChainValueRevealed execution.2.1.1 execution.1]) := by
      apply (prEvent_or_le _ WinningDecidingFirstLaneBadEventOccurs _).trans
      exact add_le_add le_rfl (prEvent_or_le _ WinningEncodingPrehitOccurs _)

end Xmss.Generic.Deciding
