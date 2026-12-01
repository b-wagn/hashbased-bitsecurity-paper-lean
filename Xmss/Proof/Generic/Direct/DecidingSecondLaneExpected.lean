import Xmss.Proof.Generic.Direct.StructuralQueries

/-! The deciding-path collision bound with its actual expected structural-query count. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1000

namespace Xmss.Generic.Deciding

variable [Code]

open Xmss.Generic.Hashing Xmss.Generic.Wots Xmss.Generic.Merkle Xmss.Generic.Verify Xmss.Generic.Keygen Xmss.Generic.Signing

theorem decidingSecondLane_afterKeygen_le_expected (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hcached : ∀ prefixResult ∈ support
        ((simulateQ romImpl (adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2),
        prefixResult.2 (CacheView.encodingInput keyResult.1.2.parameter
          prefixResult.1.1.epoch
          (prefixResult.1.1.message, prefixResult.1.1.signature.randomness)) ≠ none)
    (horient : ∀ prefixResult ∈ support
        ((simulateQ romImpl (adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2),
        prefixResult.2 (CacheView.encodingInput keyResult.1.2.parameter
          prefixResult.1.1.epoch
          (prefixResult.1.1.message, prefixResult.1.1.signature.randomness)) ≠ none →
        ∀ execution ∈ support ((simulateQ romImpl
          (verificationPhase keyResult.1.1 keyResult.1.2 prefixResult.1)).run prefixResult.2),
          execution.1.won = true →
          ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding →
          ¬ DecidingChainValueRevealed execution.2 execution.1 →
          ¬ RandomOracle.AdaptiveFreshDigestCollisionWith keyResult.2 prefixResult.2
            (keygenStructuralTargetInput keyResult.1.2 keyResult.2) →
          RandomOracle.AdaptiveFreshDigestCollisionWith prefixResult.2 execution.2
            (decidingTargetInput keyResult.1.2 keyResult.2 prefixResult.1.1.epoch
              (outcomeDecidingChain prefixResult.2
                ⟨keyResult.1.1, keyResult.1.2, prefixResult.1.1, prefixResult.1.2, false⟩)))
    (hcount : ∀ (leafIndex : LeafIndex) (message : Message) (signature : Signature)
        (chain : ChainIndex) (initialCache : QueryCache HashSpec),
        expectedSimulatedQueryCount romImpl
          (RandomOracle.IsRelevantHashQuery fun input =>
            decidingTargetInput keyResult.1.2 keyResult.2 leafIndex chain input ≠ input)
          (precomputedScheme.verify keyResult.1.1 leafIndex message signature) initialCache ≤ 48) :
    Pr{let execution ← ((simulateQ romImpl (adversaryPhase adversary keyResult.1.1 keyResult.1.2 >>=
        verificationPhase keyResult.1.1 keyResult.1.2)).run keyResult.2)}[execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
          ¬ DecidingChainValueRevealed execution.2 execution.1] ≤
      expectedSimulatedQueryCount romImpl
        (RandomOracle.IsRelevantHashQuery fun input =>
          keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
        (adversaryPhase adversary keyResult.1.1 keyResult.1.2) keyResult.2 /
          ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
        (48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
  classical
  let event : GameOutcome × QueryCache HashSpec → Prop := fun execution =>
    execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
      ¬ DecidingChainValueRevealed execution.2 execution.1
  let collision : (Forgery × QueryLog SigningSpec) × QueryCache HashSpec → Prop :=
    fun prefixResult => RandomOracle.AdaptiveFreshDigestCollisionWith keyResult.2 prefixResult.2
      (keygenStructuralTargetInput keyResult.1.2 keyResult.2)
  let adversaryRun := (simulateQ romImpl
    (adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2
  have hpointwise : ∀ prefixResult ∈ support adversaryRun,
      Pr{let x ← ((simulateQ romImpl
          (verificationPhase keyResult.1.1 keyResult.1.2 prefixResult.1)).run prefixResult.2)}[event x] ≤
        (if collision prefixResult then 1 else 0) +
          (48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
    intro prefixResult hprefix
    by_cases hcollision : collision prefixResult
    · rw [ite_eq_left hcollision]
      exact le_add_right (prEvent_le_one _)
    · rw [ite_eq_right hcollision, zero_add]
      calc
        _ ≤ expectedSimulatedQueryCount romImpl
              (RandomOracle.IsRelevantHashQuery fun input =>
                decidingTargetInput keyResult.1.2 keyResult.2 prefixResult.1.1.epoch
                  (outcomeDecidingChain prefixResult.2
                    ⟨keyResult.1.1, keyResult.1.2, prefixResult.1.1, prefixResult.1.2, false⟩)
                  input ≠ input)
              (verificationPhase keyResult.1.1 keyResult.1.2 prefixResult.1) prefixResult.2 /
              ((2 ^ digestBits : ℕ) : ℝ≥0∞) :=
          RandomOracle.mixed_adaptiveFreshDigestCollisionWith_le_expected_moved _ _ _ event
            (fun execution hexecution hwin =>
              horient prefixResult hprefix (hcached prefixResult hprefix) execution hexecution
                hwin.1 hwin.2.1 hwin.2.2 hcollision)
        _ ≤ _ := by
          gcongr
          rw [expectedQueries_verificationPhase_eq]
          exact hcount _ _ _ _ _
  rw [simulateQ_bind, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
  calc
    ∑' prefixResult, Pr{let x ← adversaryRun}[x = prefixResult] *
        Pr{let x ← ((simulateQ romImpl
          (verificationPhase keyResult.1.1 keyResult.1.2 prefixResult.1)).run prefixResult.2)}[event x] ≤
      ∑' prefixResult, Pr{let x ← adversaryRun}[x = prefixResult] *
        ((if collision prefixResult then 1 else 0) +
          (48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) := by
      apply tsum_le_tsum
      intro prefixResult
      beta_reduce
      by_cases hprefix : prefixResult ∈ support adversaryRun
      · gcongr
        exact hpointwise prefixResult hprefix
      · rw [(prEvent_eq_zero_of_not_mem_support _) hprefix, zero_mul, zero_mul]
    _ = (∑' prefixResult, Pr{let x ← adversaryRun}[x = prefixResult] *
          (if collision prefixResult then 1 else 0)) +
        ∑' prefixResult, Pr{let x ← adversaryRun}[x = prefixResult] *
          ((48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) := by
      rw [← tsum_add]
      apply tsum_congr
      intro prefixResult
      rw [mul_add]
    _ ≤ _ := by
      gcongr
      · have hind : (∑' prefixResult, Pr{let x ← adversaryRun}[x = prefixResult] *
            (if collision prefixResult then 1 else 0)) = Pr{let x ← adversaryRun}[collision x] := by
          rw [OracleComp.prEvent_eq_tsum_ite]
          apply tsum_congr
          intro prefixResult
          split_ifs <;> simp
        rw [hind]
        calc
          Pr{let x ← adversaryRun}[collision x] ≤
              expectedSimulatedQueryCount romImpl
                (RandomOracle.IsRelevantHashQuery fun input =>
                  keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
                (adversaryPhase adversary keyResult.1.1 keyResult.1.2) keyResult.2 /
                ((2 ^ digestBits : ℕ) : ℝ≥0∞) :=
            RandomOracle.mixed_adaptiveFreshDigestCollisionWith_le_expected_moved _ _ _ collision
              (fun _ _ h => h)
          _ ≤ _ := le_rfl
      · exact Direct.tsum_probOutput_mul_le _ _ _ fun _ => le_rfl

/-- With the forged encoding already cached, the second lane costs the actual expected
structural count plus at most 48 queries along the deciding verification path. -/
theorem decidingSecondLane_probability_le_expected (adversary : Adversary)
    (hcached : ∀ keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅),
      ∀ prefixResult ∈ support
        ((simulateQ romImpl (adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2),
        prefixResult.2 (CacheView.encodingInput keyResult.1.2.parameter
          prefixResult.1.1.epoch
          (prefixResult.1.1.message, prefixResult.1.1.signature.randomness)) ≠ none) :
    Pr{let execution ← detailedGameWithCache precomputedScheme adversary}[execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
          ¬ DecidingChainValueRevealed execution.2 execution.1] ≤
      Direct.expectedDirectStructuralQueries adversary / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
        (48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
  unfold detailedGameWithCache detailedGameCore
  simp only [detailedGameAfterKeygen_eq_phases]
  rw [simulateQ_bind, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
  let count := fun keyResult : (PublicKey × SecretKey) × QueryCache HashSpec =>
    expectedSimulatedQueryCount
      (cappedUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
      (Direct.IsDirectStructuralQuery keyResult.1.2 keyResult.2)
      (adversary.main keyResult.1.1) keyResult.2
  calc
    _ ≤ ∑' keyResult, Pr{let x ← (simulateQ romImpl precomputedScheme.keygen).run ∅}[x = keyResult] *
        (count keyResult / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
          (48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) := by
      apply tsum_le_tsum
      intro keyResult
      beta_reduce
      by_cases hkeygen : keyResult ∈ support
          ((simulateQ romImpl precomputedScheme.keygen).run ∅)
      · apply mul_le_mul' le_rfl
        have hbound := decidingSecondLane_afterKeygen_le_expected adversary keyResult
          (hcached keyResult hkeygen)
          (by
            intro prefixResult hprefix hcache execution hafter hwin hencoding hrevealed hcollision
            exact deciding_afterKeygen_orientation adversary keyResult hkeygen prefixResult hprefix
              hcache execution hafter hwin hencoding hrevealed hcollision)
          (by
            intro leafIndex message signature chain initialCache
            simpa only [decidingQueryBound_eq, Nat.cast_ofNat] using
              expectedSimulatedQueryCount_verify_deciding_le keyResult.1.2 keyResult.2
                keyResult.1.1 (keygen_publicKey_parameter_eq keyResult hkeygen)
                leafIndex message signature chain initialCache)
        rw [Direct.expectedStructuralQueries_adversaryPhase_eq] at hbound
        exact hbound
      · simp [(prEvent_eq_zero_of_not_mem_support _) hkeygen]
    _ = Direct.expectedDirectStructuralQueries adversary / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
        ∑' keyResult, Pr{let x ← (simulateQ romImpl precomputedScheme.keygen).run ∅}[x = keyResult] *
          ((48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) := by
      simp_rw [mul_add, div_eq_mul_inv, ← mul_assoc]
      rw [tsum_add, ENNReal.tsum_mul_right]
      rfl
    _ ≤ _ := add_le_add le_rfl (Direct.tsum_probOutput_mul_le _ _ _ fun _ => le_rfl)

end Xmss.Generic.Deciding
