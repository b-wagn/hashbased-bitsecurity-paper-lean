import Xmss.Proof.Generic.Deterministic.TrialLoop
import Xmss.Proof.Generic.StatementLemmas

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

open DeterministicSigning

set_option maxRecDepth 4096
set_option maxHeartbeats 100000

attribute [local irreducible] Signing.precomputedSignAttempt

variable {State : Type}

def trialKernel (_ : Trial) (output : Digest) : StateT State ProbComp Digest := pure output

theorem trialTableRun_eq (handler : QueryImpl OracleWorld (StateT State ProbComp)) (tape : TrialTape)
    (secretKey : Xmss.Generic.SecretKey) (leafIndex : LeafIndex) (message : Message) (attempts trial : Nat) :
    tableRun handler trialKernel tape (trialLoop secretKey leafIndex message attempts trial) =
      simulateQ handler (liftM (tableSignFrom (fun position => tape position.2) secretKey leafIndex message attempts trial :
        OracleComp HashSpec TrialResult) : OracleComp OracleWorld TrialResult) := by
  induction attempts generalizing trial with
  | zero => rfl
  | succ attempts ih =>
      simp only [trialLoop, tableSignFrom, tableRun, simulateQ_bind, simulateQ_spec_query,
        liftM_bind]
      change (pure (tape (BitVec.ofNat 32 trial)) >>= fun output =>
        simulateQ (handler + (⟨fun input => trialKernel input (tape input)⟩ :
            QueryImpl TrialSpec (StateT State ProbComp)))
          (baseLift (liftM (Signing.precomputedSignAttempt secretKey leafIndex message (output) : OracleComp HashSpec _) :
            OracleComp OracleWorld _) : OracleComp TrialWorld _) >>= _) = _
      rw [pure_bind, simulateQ_baseLift]
      apply congrArg (fun k => simulateQ handler
        (liftM (Signing.precomputedSignAttempt secretKey leafIndex message ((tape (BitVec.ofNat 32 trial)))) :
          OracleComp OracleWorld _) >>= k)
      funext attempt
      cases attempt with
      | none => exact ih _
      | some result => rfl

omit [Code] in
theorem evalDist_randomizer : 𝒟[($ᵗ Digest : ProbComp Digest)] = 𝒟[Signing.signingRandomness] := by
  rw [Signing.signingRandomness_eq]

theorem run_freshTrialLoop_succ (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : Xmss.Generic.SecretKey) (leafIndex : LeafIndex) (message : Message) (attempts trial : Nat) (state : State) :
    (freshRun (worldHandler hash) trialKernel (trialLoop secretKey leafIndex message (attempts + 1) trial)).run state = (do
      let output ← ($ᵗ Digest : ProbComp Digest)
      let result ← (simulateQ (worldHandler hash) (liftM
        (Signing.precomputedSignAttempt secretKey leafIndex message (output) : OracleComp HashSpec _) : OracleComp OracleWorld _)).run state
      (freshRun (worldHandler hash) trialKernel (match result.1 with
        | none => trialLoop secretKey leafIndex message attempts (trial + 1)
        | some signature => pure (some signature))).run result.2) := by
  rw [trialLoop, freshRun_request_bind]
  simp only [trialKernel, pure_bind]
  simp_rw [freshRun_baseLift_bind]
  simp only [StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]
  apply bind_congr
  intro output
  apply bind_congr
  intro result
  cases result.1 <;> rfl

theorem run_randomTrialLoop_succ (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : Xmss.Generic.SecretKey) (leafIndex : LeafIndex) (message : Message) (attempts : Nat) (state : State) :
    (simulateQ (worldHandler hash) (Signing.precomputedSignBoundedAttempts (attempts + 1) secretKey leafIndex message)).run state = (do
      let randomness ← Signing.signingRandomness
      let result ← (simulateQ (worldHandler hash) (liftM
        (Signing.precomputedSignAttempt secretKey leafIndex message randomness : OracleComp HashSpec _) : OracleComp OracleWorld _)).run state
      (simulateQ (worldHandler hash) (match result.1 with
        | none => Signing.precomputedSignBoundedAttempts attempts secretKey leafIndex message
        | some signature => pure (some signature))).run result.2) := by
  rw [Signing.precomputedSignBoundedAttempts, worldHandler_sampling_bind]
  apply bind_congr
  intro randomness
  simp only [simulateQ_bind, StateT.run_bind]
  apply bind_congr
  intro result
  cases result.1 <;> rfl

theorem evalDistEq_freshTrialLoop (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : Xmss.Generic.SecretKey) (leafIndex : LeafIndex) (message : Message) (attempts trial : Nat) (state : State) :
    (freshRun (worldHandler hash) trialKernel (trialLoop secretKey leafIndex message attempts trial)).run state =ᵈ
      (simulateQ (worldHandler hash) (Signing.precomputedSignBoundedAttempts attempts secretKey leafIndex message)).run state := by
  induction attempts generalizing trial state with
  | zero => exact EvalDistEq.rfl
  | succ attempts ih =>
      rw [run_freshTrialLoop_succ, run_randomTrialLoop_succ, Signing.signingRandomness_eq]
      refine EvalDistEq.bind_right _ fun output => EvalDistEq.bind_right _ fun result => ?_
      cases result.1 with
      | none => exact ih (trial + 1) result.2
      | some indices => exact EvalDistEq.rfl

noncomputable local instance : SampleableType TrialTape := trialTapeSampleableType

theorem evalDistEq_tableSignFrom (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : Xmss.Generic.SecretKey) (leafIndex : LeafIndex) (message : Message) (attempts trial : Nat)
    (hbound : trial + attempts ≤ 2 ^ 32) (state : State) :
    (do
      let tape ← sampleTrialTape
      (simulateQ (worldHandler hash) (liftM (tableSignFrom (fun position => tape position.2)
        secretKey leafIndex message attempts trial : OracleComp HashSpec TrialResult) :
          OracleComp OracleWorld TrialResult)).run state : ProbComp (TrialResult × State)) =ᵈ
      (simulateQ (worldHandler hash) (Signing.precomputedSignBoundedAttempts attempts secretKey leafIndex message)).run state := by
  simp_rw [← trialTableRun_eq]
  exact ((freshRequests_trialLoop secretKey leafIndex message attempts trial hbound).evalDistEq_tableRun
    (worldHandler hash) trialKernel state).trans
      (evalDistEq_freshTrialLoop hash secretKey leafIndex message attempts trial state)

theorem evalDist_tableSignFrom [MeasurableSpace (TrialResult × State)]
    (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : Xmss.Generic.SecretKey) (leafIndex : LeafIndex) (message : Message) (attempts trial : Nat)
    (hbound : trial + attempts ≤ 2 ^ 32) (state : State) :
    𝒟[do
      let tape ← sampleTrialTape
      (simulateQ (worldHandler hash) (liftM (tableSignFrom (fun position => tape position.2)
        secretKey leafIndex message attempts trial : OracleComp HashSpec TrialResult) : OracleComp OracleWorld TrialResult)).run state] =
      𝒟[(simulateQ (worldHandler hash) (Signing.precomputedSignBoundedAttempts attempts secretKey leafIndex message)).run state] :=
  (evalDistEq_tableSignFrom hash secretKey leafIndex message attempts trial hbound state).evalDist_eq

end Xmss.Generic.Seeded
