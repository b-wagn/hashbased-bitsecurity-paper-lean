import Xmss.Proof.Generic.Direct.DecidingSecondLaneExpected
import Xmss.Proof.Generic.Direct.DecidingPrefix
import Xmss.Proof.TargetSum.EncodingAcceptanceBudget
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! The free deciding verification path is needed only after an encoding has been accepted. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1000

open Xmss.Generic

namespace Xmss.TargetSum.Deciding

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.Generic.Keygen Signing

theorem winning_verification_hasAcceptedEncoding_at_prefix (adversary : Adversary)
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅))
    (prefixResult : (Forgery × QueryLog SigningSpec) × QueryCache HashSpec)
    (hprefix : prefixResult ∈ support ((simulateQ romImpl
      (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (hcached : prefixResult.2 (CacheView.encodingInput keyResult.1.2.parameter
      prefixResult.1.1.epoch (prefixResult.1.1.message, prefixResult.1.1.signature.randomness)) ≠ none)
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support ((simulateQ romImpl
      (Deciding.verificationPhase keyResult.1.1 keyResult.1.2 prefixResult.1)).run prefixResult.2))
    (hwin : execution.1.won = true) :
    HasAcceptedEncoding keyResult.1.2.parameter prefixResult.2 := by
  have hfull := Deciding.afterKeygen_of_phases adversary keyResult.1.1 keyResult.1.2 keyResult.2
    prefixResult hprefix execution hafter
  have hgame := CappedLeaf.afterKeygen_execution_mem_detailedGame adversary keyResult hkey
    execution hfull
  obtain ⟨event, hevent⟩ := winning_outcome_has_badEvent execution.2 execution.1
    (capped_detailed_execution_consistent adversary execution hgame) hwin
  obtain ⟨encoding, hdecode⟩ := WinningOutcomeBadEventOccurs.forgery_decode ⟨hwin, hevent⟩
  have hfields := Deciding.verificationPhase_support _ _ _ _ _ hafter
  rw [hfields.2.1, hfields.2.2.1] at hdecode
  replace hdecode := CacheView.decodeDigest_of_decodedEncoding hdecode
  rw [← Deciding.encodingHash_eq_of_cached prefixResult.2 execution.2
    (xmssRom_cache_le _ prefixResult.2 execution hafter) _ _ _ hcached] at hdecode
  exact hasAcceptedEncoding_of_decode _ _ _ _ _ _ (TargetSum.decodedEncoding_of_decodeDigest hdecode)

theorem decidingSecondLane_afterKeygen_le_expected_accepted (adversary : Adversary)
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅))
    (hcached : ∀ prefixResult ∈ support ((simulateQ romImpl
        (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2),
      prefixResult.2 (CacheView.encodingInput keyResult.1.2.parameter prefixResult.1.1.epoch
        (prefixResult.1.1.message, prefixResult.1.1.signature.randomness)) ≠ none) :
    Pr{let execution ← ((simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2 >>=
        Deciding.verificationPhase keyResult.1.1 keyResult.1.2)).run keyResult.2)}[execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
          ¬ Deciding.DecidingChainValueRevealed execution.2 execution.1] ≤
      expectedSimulatedQueryCount romImpl
        (RandomOracle.IsRelevantHashQuery fun input =>
          keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
        (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2) keyResult.2 /
          ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
        Pr{let result ← (simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2}[HasAcceptedEncoding keyResult.1.2.parameter result.2] *
            ((48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) := by
  classical
  let event : GameOutcome × QueryCache HashSpec → Prop := fun execution =>
    execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
      ¬ Deciding.DecidingChainValueRevealed execution.2 execution.1
  let collision : (Forgery × QueryLog SigningSpec) × QueryCache HashSpec → Prop :=
    fun result => RandomOracle.AdaptiveFreshDigestCollisionWith keyResult.2 result.2
      (keygenStructuralTargetInput keyResult.1.2 keyResult.2)
  let accepted : (Forgery × QueryLog SigningSpec) × QueryCache HashSpec → Prop :=
    fun result => HasAcceptedEncoding keyResult.1.2.parameter result.2
  let adversaryRun := (simulateQ romImpl
    (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2
  let rate := (48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)
  have hpointwise : ∀ result ∈ support adversaryRun,
      Pr{let x ← ((simulateQ romImpl
        (Deciding.verificationPhase keyResult.1.1 keyResult.1.2 result.1)).run result.2)}[event x] ≤
          (if collision result then 1 else 0) + (if accepted result then rate else 0) := by
    intro result hresult
    by_cases haccepted : accepted result
    · rw [ite_eq_left haccepted]
      by_cases hcollision : collision result
      · rw [ite_eq_left hcollision]
        exact le_add_right (prEvent_le_one _)
      · rw [ite_eq_right hcollision, zero_add]
        calc
          _ ≤ expectedSimulatedQueryCount romImpl
                (RandomOracle.IsRelevantHashQuery fun input =>
                  Deciding.decidingTargetInput keyResult.1.2 keyResult.2 result.1.1.epoch
                    (Deciding.outcomeDecidingChain result.2
                      ⟨keyResult.1.1, keyResult.1.2, result.1.1, result.1.2, false⟩)
                    input ≠ input)
                (Deciding.verificationPhase keyResult.1.1 keyResult.1.2 result.1) result.2 /
                ((2 ^ digestBits : ℕ) : ℝ≥0∞) :=
            RandomOracle.mixed_adaptiveFreshDigestCollisionWith_le_expected_moved _ _ _ event
              (fun execution hexecution hwin => Deciding.deciding_afterKeygen_orientation adversary
                keyResult hkey result hresult (hcached result hresult) execution hexecution
                hwin.1 hwin.2.1 hwin.2.2 hcollision)
          _ ≤ rate := by
            apply ENNReal.div_le_div _ le_rfl
            rw [Deciding.expectedQueries_verificationPhase_eq]
            simpa only [Deciding.decidingQueryBound_eq, Nat.cast_ofNat] using
              Deciding.expectedSimulatedQueryCount_verify_deciding_le keyResult.1.2 keyResult.2
                keyResult.1.1 (Deciding.keygen_publicKey_parameter_eq keyResult hkey)
                result.1.1.epoch result.1.1.message result.1.1.signature _ result.2
    · have hzero : Pr{let x ← ((simulateQ romImpl
          (Deciding.verificationPhase keyResult.1.1 keyResult.1.2 result.1)).run result.2)}[event x] = 0 := by
        apply prEvent_eq_zero_of_forall_mem_support
        intro execution hexecution hwin
        exact haccepted (winning_verification_hasAcceptedEncoding_at_prefix adversary keyResult
          hkey result hresult (hcached result hresult) execution hexecution hwin.1)
      rw [hzero]
      exact zero_le
  rw [simulateQ_bind, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' result, Pr{let x ← adversaryRun}[x = result] *
        ((if collision result then 1 else 0) + (if accepted result then rate else 0)) := by
      apply tsum_le_tsum
      intro result
      beta_reduce
      by_cases hresult : result ∈ support adversaryRun
      · exact mul_le_mul' le_rfl (hpointwise result hresult)
      · change Pr{let x ← adversaryRun}[x = result] * _ ≤ _
        rw [(prEvent_eq_zero_of_not_mem_support _) hresult, zero_mul, zero_mul]
    _ = Pr{let x ← adversaryRun}[collision x] + Pr{let x ← adversaryRun}[accepted x] * rate := by
      simp_rw [mul_add]
      rw [tsum_add, OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite,
        ← ENNReal.tsum_mul_right]
      congr 1 <;> apply tsum_congr <;> intro result <;> split_ifs <;> simp
    _ ≤ _ := add_le_add
      (RandomOracle.mixed_adaptiveFreshDigestCollisionWith_le_expected_moved _ _ _ collision
        (fun _ _ h => h)) le_rfl

noncomputable def expectedPrefixEncodingQueries (adversary : Adversary) : ℝ≥0∞ :=
  ∑' keyResult, Pr{let x ← (simulateQ romImpl precomputedScheme.keygen).run ∅}[x = keyResult] *
    expectedSimulatedQueryCount romImpl
      (CappedEncodingMonitor.IsEncodingHashQuery keyResult.1.2.parameter)
      (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2) keyResult.2

end Xmss.TargetSum.Deciding
