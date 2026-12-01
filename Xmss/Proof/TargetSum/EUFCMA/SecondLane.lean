import Xmss.Proof.TargetSum.EUFCMA.PhaseAcceptance
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! The standard second-lane bound: direct structural queries pay for prefix
collisions; direct encoding queries pay for the 48-query verification allowance. -/

open OracleComp OracleSpec ENNReal

set_option maxRecDepth 1000

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA
open Xmss.EUFCMA

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.Generic.Keygen Signing Deciding

theorem decidingSecondLane_afterKeygen_le_expected_accepted (adversary : Adversary)
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅))
    (hcached : ∀ prefixResult ∈ support ((simulateQ romImpl
        (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2),
      prefixResult.2 (CacheView.encodingInput keyResult.1.2.parameter prefixResult.1.1.epoch
        (prefixResult.1.1.message, prefixResult.1.1.signature.randomness)) ≠ none) :
    Pr{let execution ← ((simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2 >>=
        Deciding.verificationPhase keyResult.1.1 keyResult.1.2)).run keyResult.2)}[standardWon execution.1 = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
          ¬ Deciding.DecidingChainValueRevealed execution.2 execution.1] ≤
      expectedSimulatedQueryCount romImpl
        (RandomOracle.IsRelevantHashQuery fun input =>
          keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
        (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2) keyResult.2 /
          ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
        Pr{let result ← (simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2}[HasFreshAcceptedEncodingInLog keyResult.1.2.parameter result.2 result.1.2] *
            ((48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) := by
  classical
  let event : GameOutcome × QueryCache HashSpec → Prop := fun execution =>
    standardWon execution.1 = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
      ¬ Deciding.DecidingChainValueRevealed execution.2 execution.1
  let collision : (Forgery × QueryLog SigningSpec) × QueryCache HashSpec → Prop :=
    fun result => RandomOracle.AdaptiveFreshDigestCollisionWith keyResult.2 result.2
      (keygenStructuralTargetInput keyResult.1.2 keyResult.2)
  let accepted : (Forgery × QueryLog SigningSpec) × QueryCache HashSpec → Prop :=
    fun result => HasFreshAcceptedEncodingInLog keyResult.1.2.parameter result.2 result.1.2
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
                (strongWon_of_standardWon execution.1 hwin.1) hwin.2.1 hwin.2.2 hcollision)
          _ ≤ rate := by
            apply ENNReal.div_le_div _ le_rfl
            rw [Deciding.expectedQueries_verificationPhase_eq]
            simpa only [Deciding.decidingQueryBound_eq, Nat.cast_ofNat] using
              Deciding.expectedSimulatedQueryCount_verify_deciding_le keyResult.1.2 keyResult.2
                keyResult.1.1 (Deciding.keygen_publicKey_parameter_eq keyResult hkey)
                result.1.1.epoch result.1.1.message result.1.1.signature _ result.2
    · have hzero : Pr{let x ← ((simulateQ romImpl
          (Deciding.verificationPhase keyResult.1.1 keyResult.1.2 result.1)).run result.2)}[event x] = 0 := by
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun execution hexecution hwin => ?_
        exact haccepted (winning_verification_hasFreshAcceptedEncoding_at_prefix adversary keyResult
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

theorem decidingSecondLane_probability_le_expectedEncoding (adversary : Adversary)
    (hcached : ∀ keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅),
      ∀ result ∈ support ((simulateQ romImpl
        (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2),
        result.2 (CacheView.encodingInput keyResult.1.2.parameter result.1.1.epoch
          (result.1.1.message, result.1.1.signature.randomness)) ≠ none) :
    Pr{let execution ← detailedGameWithCache precomputedScheme adversary}[standardWon execution.1 = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
          ¬ Deciding.DecidingChainValueRevealed execution.2 execution.1] ≤
      Direct.expectedDirectStructuralQueries adversary / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
        Direct.expectedDirectEncodingQueries adversary *
          (TargetSum.acceptanceProbability * ((48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞))) := by
  unfold detailedGameWithCache detailedGameCore
  simp only [Deciding.detailedGameAfterKeygen_eq_phases]
  rw [simulateQ_bind, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
  let structural := fun keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec =>
    expectedSimulatedQueryCount
      (cappedUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
      (Direct.IsDirectStructuralQuery keyResult.1.2 keyResult.2)
      (adversary.main keyResult.1.1) keyResult.2
  let encoding := fun keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec =>
    expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
      (Direct.IsDirectEncodingQuery keyResult.1.2.parameter)
      (adversary.main keyResult.1.1) keyResult.2
  let rate := TargetSum.acceptanceProbability *
    ((48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞))
  calc
    _ ≤ ∑' keyResult, Pr{let x ← (simulateQ romImpl precomputedScheme.keygen).run ∅}[x = keyResult] *
        (structural keyResult / ((2 ^ digestBits : ℕ) : ℝ≥0∞) + encoding keyResult * rate) := by
      apply tsum_le_tsum
      intro keyResult
      beta_reduce
      by_cases hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅)
      · apply mul_le_mul' le_rfl
        have hsecond := decidingSecondLane_afterKeygen_le_expected_accepted adversary keyResult
          hkey (hcached keyResult hkey)
        rw [Direct.expectedStructuralQueries_adversaryPhase_eq] at hsecond
        apply hsecond.trans
        apply add_le_add le_rfl
        have haccepted := freshAccepted_adversaryPhase_le_expectedDirect adversary
          keyResult.1.1 keyResult.1.2 keyResult.2
          (Keygen.precomputedKeygen_cache_none_encodingInput keyResult hkey)
        calc
          _ ≤ (TargetSum.acceptanceProbability * encoding keyResult) *
              ((48 : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) := mul_le_mul' haccepted le_rfl
          _ = encoding keyResult * rate := by dsimp only [rate]; ac_rfl
      · rw [(prEvent_eq_zero_of_not_mem_support _) hkey, zero_mul, zero_mul]
    _ = _ := by
      simp_rw [mul_add, div_eq_mul_inv, ← mul_assoc]
      rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      change Direct.expectedDirectStructuralQueries adversary * _ +
        Direct.expectedDirectEncodingQueries adversary * rate = _
      simp only [rate, div_eq_mul_inv, mul_assoc]

/-- info: 'Xmss.TargetSum.EUFCMA.decidingSecondLane_probability_le_expectedEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decidingSecondLane_probability_le_expectedEncoding

end Xmss.TargetSum.EUFCMA
