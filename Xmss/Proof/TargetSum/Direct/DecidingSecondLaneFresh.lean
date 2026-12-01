import Xmss.Proof.TargetSum.Direct.QueriedEncodingAcceptance
import Xmss.Proof.TargetSum.Direct.SourceSignerQueries
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! The second-lane acceptance bound for arbitrary adversaries. A final fresh encoding
contributes its acceptance probability, without increasing the structural query count. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false

open Xmss.Generic

namespace Xmss.TargetSum.Deciding

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.Generic.Keygen Xmss.TargetSum.Signing Xmss.Generic.Signing Direct

theorem decidingSecondLane_afterKeygen_le_expectedEncoding_add_fresh (adversary : Adversary)
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅)) :
    Pr{let execution ← ((simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2 >>=
        Deciding.verificationPhase keyResult.1.1 keyResult.1.2)).run keyResult.2)}[execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
          ¬ Deciding.DecidingChainValueRevealed execution.2 execution.1] ≤
      expectedSimulatedQueryCount romImpl
        (RandomOracle.IsRelevantHashQuery fun input => keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
        (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2) keyResult.2 /
          ((2 ^ digestBits : Nat) : ℝ≥0∞) +
      (expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery keyResult.1.2.parameter)
          (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2) keyResult.2 +
        Pr{let result ← (simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2}[result.2 (Direct.forgeryEncodingInput keyResult.1.1 result.1.1) = none]) *
        (TargetSum.acceptanceProbability * ((48 : ℝ≥0∞) / ((2 ^ digestBits : Nat) : ℝ≥0∞))) := by
  have hparameter := Deciding.keygen_publicKey_parameter_eq keyResult hkey
  have hsecond := decidingSecondLane_afterKeygen_le_expected_accepted
    (Direct.withForgedEncodingQuery adversary) keyResult hkey (fun result hresult => by
      have hcached := Direct.adversaryPhase_withForgedEncodingQuery_cached adversary keyResult.1.1 keyResult.1.2
        keyResult.2 result hresult
      rw [hparameter] at hcached
      exact hcached)
  rw [← Deciding.detailedGameAfterKeygen_eq_phases,
    Direct.simulateQ_romImpl_detailedGameAfterKeygen_withForgedEncodingQuery,
    Deciding.detailedGameAfterKeygen_eq_phases,
    expectedStructuralQueries_withForgedEncodingQuery_eq _ _ _ hparameter] at hsecond
  apply hsecond.trans
  apply add_le_add le_rfl
  apply (mul_le_mul' (acceptedPrefix_withForgedEncodingQuery_probability_le_expected adversary
    keyResult.1.1 keyResult.1.2 keyResult.2 (precomputedKeygen_no_acceptedEncoding keyResult hkey)) le_rfl).trans_eq
  ac_rfl

noncomputable def forgedEncodingFreshProbability (adversary : Adversary) : ℝ≥0∞ :=
  ∑' keyResult, Pr{let x ← (simulateQ romImpl precomputedScheme.keygen).run ∅}[x = keyResult] *
    Pr{let result ← (simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2}[result.2 (Direct.forgeryEncodingInput keyResult.1.1 result.1.1) = none]

theorem forgedEncodingFreshProbability_le_one (adversary : Adversary) :
    forgedEncodingFreshProbability adversary ≤ 1 := by
  unfold forgedEncodingFreshProbability
  exact Direct.tsum_probOutput_mul_le _ _ _ (fun _ => (prEvent_le_one _))

theorem decidingSecondLane_probability_le_expectedEncoding_add_fresh (adversary : Adversary) :
    Pr{let execution ← detailedGameWithCache precomputedScheme adversary}[execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
          ¬ Deciding.DecidingChainValueRevealed execution.2 execution.1] ≤
      Direct.expectedDirectStructuralQueries adversary / ((2 ^ digestBits : Nat) : ℝ≥0∞) +
        (expectedPrefixEncodingQueries adversary + forgedEncodingFreshProbability adversary) *
          (TargetSum.acceptanceProbability * ((48 : ℝ≥0∞) / ((2 ^ digestBits : Nat) : ℝ≥0∞))) := by
  unfold detailedGameWithCache detailedGameCore
  simp only [Deciding.detailedGameAfterKeygen_eq_phases]
  rw [simulateQ_bind, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
  let structural := fun keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec =>
    expectedSimulatedQueryCount
      (cappedUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
      (Direct.IsDirectStructuralQuery keyResult.1.2 keyResult.2) (adversary.main keyResult.1.1) keyResult.2
  let encoding := fun keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec =>
    expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery keyResult.1.2.parameter)
      (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2) keyResult.2
  let fresh := fun keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec =>
    Pr{let result ← (simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run keyResult.2}[result.2 (Direct.forgeryEncodingInput keyResult.1.1 result.1.1) = none]
  let rate := TargetSum.acceptanceProbability * ((48 : ℝ≥0∞) / ((2 ^ digestBits : Nat) : ℝ≥0∞))
  calc
    _ ≤ ∑' keyResult, Pr{let x ← (simulateQ romImpl precomputedScheme.keygen).run ∅}[x = keyResult] *
        (structural keyResult / ((2 ^ digestBits : Nat) : ℝ≥0∞) +
          (encoding keyResult + fresh keyResult) * rate) := by
      apply tsum_le_tsum
      intro keyResult
      beta_reduce
      by_cases hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅)
      · apply mul_le_mul' le_rfl
        have h := decidingSecondLane_afterKeygen_le_expectedEncoding_add_fresh adversary keyResult hkey
        rw [Direct.expectedStructuralQueries_adversaryPhase_eq] at h
        exact h
      · rw [(prEvent_eq_zero_of_not_mem_support _) hkey, zero_mul, zero_mul]
    _ = _ := by
      simp only [mul_add, add_mul, div_eq_mul_inv, ← mul_assoc, tsum_add,
        ENNReal.tsum_mul_right]
      change Direct.expectedDirectStructuralQueries adversary * _ +
        (expectedPrefixEncodingQueries adversary * _ + forgedEncodingFreshProbability adversary * _) = _
      simp only [rate, div_eq_mul_inv]
      ring

theorem decidingSecondLane_probability_le_source_credit_add_fresh (adversary : Adversary) :
    Pr{let execution ← detailedGameWithCache precomputedScheme adversary}[execution.1.won = true ∧ ¬ OutcomeBadEventOccurs execution.2 execution.1 .encoding ∧
          ¬ Deciding.DecidingChainValueRevealed execution.2 execution.1] ≤
      Direct.expectedDirectStructuralQueries adversary / ((2 ^ digestBits : Nat) : ℝ≥0∞) +
        (Direct.expectedDirectEncodingQueries adversary + expectedSourceSignerHashes adversary +
          forgedEncodingFreshProbability adversary) *
          (TargetSum.acceptanceProbability * ((48 : ℝ≥0∞) / ((2 ^ digestBits : Nat) : ℝ≥0∞))) :=
  (decidingSecondLane_probability_le_expectedEncoding_add_fresh adversary).trans
    (add_le_add le_rfl (mul_le_mul' (add_le_add (expectedPrefixEncodingQueries_le adversary) le_rfl) le_rfl))

/-- info: 'Xmss.TargetSum.Deciding.decidingSecondLane_probability_le_source_credit_add_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decidingSecondLane_probability_le_source_credit_add_fresh

end Xmss.TargetSum.Deciding
