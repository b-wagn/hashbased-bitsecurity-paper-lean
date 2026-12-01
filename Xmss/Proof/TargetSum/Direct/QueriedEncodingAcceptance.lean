import Xmss.Proof.TargetSum.Direct.DecidingSecondLaneAccepted
import Xmss.Proof.Generic.Direct.ForgedEncodingQuery
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! Moving the verifier's encoding query into the prefix preserves structural cost.
Only a fresh query can create an accepted encoding in a rejecting prefix cache. -/

open OracleComp OracleSpec ENNReal
open scoped Classical

set_option backward.isDefEq.respectTransparency false

open Xmss.Generic

namespace Xmss.TargetSum.Direct

theorem hasAcceptedEncoding_randomOracle_probability_le (parameter : PublicParameter)
    (input : HashInput) (cache : QueryCache HashSpec) :
    Pr{let result ← (randomOracle (spec := HashSpec) input).run cache}[HasAcceptedEncoding parameter result.2] ≤
      (if HasAcceptedEncoding parameter cache then 1 else 0) +
        (if cache input = none then TargetSum.acceptanceProbability else 0) := by
  by_cases haccepted : HasAcceptedEncoding parameter cache
  · rw [ite_eq_left haccepted]
    exact le_add_right (prEvent_le_one _)
  rw [ite_eq_right haccepted, zero_add]
  cases hcache : cache input with
  | none =>
      rw [ite_eq_left rfl]
      apply (hasAcceptedEncoding_romImpl_step_le parameter (.inr input) cache haccepted).trans
      split_ifs <;> first | exact le_rfl | exact zero_le
  | some output =>
      rw [ite_eq_right (by simp), QueryImpl.withCaching_run_some _ hcache]
      simp [haccepted]

theorem adversaryPhase_withForgedEncodingQuery_eq (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : Generic.SecretKey) :
    Deciding.adversaryPhase (Direct.withForgedEncodingQuery adversary) publicKey secretKey =
      (do
        let result ← Deciding.adversaryPhase adversary publicKey secretKey
        let _ ← liftM (OracleWorld.query (.inr (Direct.forgeryEncodingInput publicKey result.1)))
        pure result) :=
  Direct.run_simulateQ_withForgedEncodingQuery adversary secretKey publicKey

theorem expectedStructuralQueries_withForgedEncodingQuery_eq (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : Generic.SecretKey) (hparameter : publicKey.parameter = secretKey.parameter)
    (targetCache initialCache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl
      (RandomOracle.IsRelevantHashQuery fun input => keygenStructuralTargetInput secretKey targetCache input ≠ input)
      (Deciding.adversaryPhase (Direct.withForgedEncodingQuery adversary) publicKey secretKey) initialCache =
    expectedSimulatedQueryCount romImpl
      (RandomOracle.IsRelevantHashQuery fun input => keygenStructuralTargetInput secretKey targetCache input ≠ input)
      (Deciding.adversaryPhase adversary publicKey secretKey) initialCache := by
  rw [adversaryPhase_withForgedEncodingQuery_eq, expectedSimulatedQueryCount_bind]
  have htail (result : (Forgery × QueryLog SigningSpec) × QueryCache HashSpec) :
      expectedSimulatedQueryCount romImpl
        (RandomOracle.IsRelevantHashQuery fun input => keygenStructuralTargetInput secretKey targetCache input ≠ input)
        (liftM (OracleWorld.query (.inr (Direct.forgeryEncodingInput publicKey result.1.1))) >>=
          fun _ => pure result.1) result.2 = 0 := by
    rw [expectedSimulatedQueryCount_query_bind]
    simp [Direct.forgeryEncodingInput, hparameter, RandomOracle.IsRelevantHashQuery,
      keygenStructuralTargetInput_encodingInput]
  simp_rw [htail, mul_zero]
  rw [tsum_zero, add_zero]

theorem acceptedPrefix_withForgedEncodingQuery_probability_le (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : Generic.SecretKey) (initialCache : QueryCache HashSpec) :
    Pr{let result ← ((simulateQ romImpl (Deciding.adversaryPhase (Direct.withForgedEncodingQuery adversary) publicKey secretKey)).run
        initialCache)}[HasAcceptedEncoding secretKey.parameter result.2] ≤
      Pr{let result ← (simulateQ romImpl (Deciding.adversaryPhase adversary publicKey secretKey)).run initialCache}[HasAcceptedEncoding secretKey.parameter result.2] +
      TargetSum.acceptanceProbability * Pr{let result ← (simulateQ romImpl (Deciding.adversaryPhase adversary publicKey secretKey)).run initialCache}[result.2 (Direct.forgeryEncodingInput publicKey result.1.1) = none] := by
  rw [adversaryPhase_withForgedEncodingQuery_eq, simulateQ_bind, StateT.run_bind,
    OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  apply tsum_le_tsum
  intro result
  beta_reduce
  rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, prEvent_map]
  have h := mul_le_mul' (le_refl (Pr{let x ← (simulateQ romImpl (Deciding.adversaryPhase adversary publicKey secretKey)).run initialCache}[x = result]))
    (hasAcceptedEncoding_randomOracle_probability_le secretKey.parameter
      (Direct.forgeryEncodingInput publicKey result.1.1) result.2)
  apply h.trans_eq
  rw [mul_add]
  congr 1
  · split_ifs <;> simp only [mul_one, mul_zero]
  · split_ifs <;> simp only [mul_zero, zero_mul, mul_comm]

theorem acceptedPrefix_withForgedEncodingQuery_probability_le_expected (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : Generic.SecretKey) (initialCache : QueryCache HashSpec)
    (hcache : ¬HasAcceptedEncoding secretKey.parameter initialCache) :
    Pr{let result ← ((simulateQ romImpl (Deciding.adversaryPhase (Direct.withForgedEncodingQuery adversary) publicKey secretKey)).run
        initialCache)}[HasAcceptedEncoding secretKey.parameter result.2] ≤
      TargetSum.acceptanceProbability *
        (expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter)
          (Deciding.adversaryPhase adversary publicKey secretKey) initialCache +
        Pr{let result ← (simulateQ romImpl (Deciding.adversaryPhase adversary publicKey secretKey)).run initialCache}[result.2 (Direct.forgeryEncodingInput publicKey result.1.1) = none]) := by
  rw [mul_add]
  exact (acceptedPrefix_withForgedEncodingQuery_probability_le adversary publicKey secretKey initialCache).trans
    (add_le_add (probEvent_hasAcceptedEncoding_le_expectedQueries _ _ _ hcache) le_rfl)

/-- info: 'Xmss.TargetSum.Direct.acceptedPrefix_withForgedEncodingQuery_probability_le_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedPrefix_withForgedEncodingQuery_probability_le_expected

/-- info: 'Xmss.TargetSum.Direct.expectedStructuralQueries_withForgedEncodingQuery_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expectedStructuralQueries_withForgedEncodingQuery_eq

end Xmss.TargetSum.Direct
