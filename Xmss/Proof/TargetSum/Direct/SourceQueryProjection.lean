import Xmss.Proof.TargetSum.ExpectedQueryProjection
import Xmss.Proof.TargetSum.Direct.SourceClassBudget
import Xmss.Proof.TargetSum.Direct.FirstLaneSigningSupport
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! The counted source's selected query counts agree with the ordinary reference phase. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false

open Xmss.Generic

namespace Xmss.TargetSum.CappedExecution

theorem countedSource_expectedQuery_eq {α : Type} (publicKey : PublicKey) (secretKey : Generic.SecretKey)
    (selected : (OracleWorld + SigningSpec).Domain → Prop) [DecidablePred selected]
    (computation : OracleComp (OracleWorld + SigningSpec) α) (state : CountedSourceState) :
    expectedSimulatedQueryCount (countedSourceImpl secretKey) selected computation state =
      expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        selected computation state.counts.cache :=
  expectedSimulatedQueryCount_eq_of_query_map_eq (countedSourceImpl secretKey)
    (cappedUnloggedMappedAdversaryImpl publicKey secretKey) (fun state => state.counts.cache)
    (countedSourceImpl_cache_projection publicKey secretKey) selected computation state

theorem reference_expectedClassBudget {α : Type} (publicKey : PublicKey) (secretKey : Generic.SecretKey)
    (targetCache initialCache : QueryCache HashSpec) (limit : Nat)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (hbudget : CountedSourceBudget secretKey limit computation (CountedSourceState.initial initialCache)) :
    expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        (Direct.IsDirectEncodingQuery secretKey.parameter) computation initialCache +
      expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        (Direct.IsDirectStructuralQuery secretKey targetCache) computation initialCache +
      expectedSimulatedQueryCount (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        Direct.IsDirectSeedQuery computation initialCache +
      2 * (∑' result, Pr{let x ← ((simulateQ (countedSourceImpl secretKey) computation).run
        (CountedSourceState.initial initialCache))}[x = result] * (result.2.counts.signing : ℝ≥0∞)) ≤ limit := by
  have h := countedSource_expectedClassBudget secretKey targetCache limit computation
    (CountedSourceState.initial initialCache) rfl hbudget
  simpa only [countedSource_expectedQuery_eq publicKey, CountedSourceState.initial] using h

/-- info: 'Xmss.TargetSum.CappedExecution.reference_expectedClassBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reference_expectedClassBudget

end Xmss.TargetSum.CappedExecution

namespace Xmss.TargetSum.Direct

noncomputable def expectedSourceSignerHashes (adversary : Adversary) : ℝ≥0∞ :=
  ∑' keyResult, Pr{let x ← (simulateQ romImpl precomputedScheme.keygen).run ∅}[x = keyResult] *
    ∑' result, Pr{let x ← ((simulateQ (CappedExecution.countedSourceImpl keyResult.1.2)
      (adversary.main keyResult.1.1)).run (CappedExecution.CountedSourceState.initial keyResult.2))}[x = result] *
        (result.2.counts.signing : ℝ≥0∞)

end Xmss.TargetSum.Direct
