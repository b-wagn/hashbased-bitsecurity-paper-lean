import Xmss.Proof.Generic.Deterministic.TrialSampling

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

theorem evalDistEq_tableSign {State : Type} (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : Xmss.Generic.SecretKey) (leafIndex : LeafIndex) (message : Message) (state : State) :
    (do
      let tape ← sampleTrialTape
      (simulateQ (worldHandler hash) (liftM (tableSign (fun position => tape position.2)
        secretKey leafIndex message : OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _)).run state :
        ProbComp (Option Signature × State)) =ᵈ
      (simulateQ (worldHandler hash) (Signing.precomputedCappedSign secretKey leafIndex message)).run state := by
  unfold tableSign Signing.precomputedCappedSign
  exact evalDistEq_tableSignFrom hash secretKey leafIndex message Code.signingAttemptLimit 0
    (by simpa using Code.signingAttemptLimit_le) state

/-- The output-measure form of `evalDistEq_tableSign`. -/
theorem evalDist_tableSign {State : Type} [MeasurableSpace (Option Signature × State)]
    (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : Xmss.Generic.SecretKey) (leafIndex : LeafIndex) (message : Message) (state : State) :
    𝒟[do
      let tape ← sampleTrialTape
      (simulateQ (worldHandler hash) (liftM (tableSign (fun position => tape position.2)
        secretKey leafIndex message : OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _)).run state] =
      𝒟[(simulateQ (worldHandler hash) (Signing.precomputedCappedSign secretKey leafIndex message)).run state] :=
  (evalDistEq_tableSign hash secretKey leafIndex message state).evalDist_eq

end Xmss.Generic.Seeded
