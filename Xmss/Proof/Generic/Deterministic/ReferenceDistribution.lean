import Xmss.Proof.Generic.Deterministic.TableToReference
import Xmss.Proof.Generic.Seeded.HashTrace

open OracleComp OracleSpec ENNReal

namespace Xmss.Generic.Seeded

variable [Code]

set_option maxRecDepth 4096

attribute [local irreducible] gameAfterSecrets

omit [Code] in
theorem evalDistEq_parameter_continuation {α : Type} (next : PublicParameter → ProbComp α) :
    (do let output ← ($ᵗ Digest : ProbComp Digest); next (output)) =ᵈ
      (do let parameter ← Keygen.samplePublicParameter; next parameter) := by
  unfold Keygen.samplePublicParameter
  exact EvalDistEq.rfl

omit [Code] in
/-- The output-measure form of `evalDistEq_parameter_continuation`. -/
theorem evalDist_parameter_continuation {α : Type} [MeasurableSpace α]
    (next : PublicParameter → ProbComp α) :
    𝒟[do let output ← ($ᵗ Digest : ProbComp Digest); next (output)] =
      𝒟[do let parameter ← Keygen.samplePublicParameter; next parameter] :=
  (evalDistEq_parameter_continuation next).evalDist_eq

theorem evalDistEq_secrets_continuation {α : Type} (next : ChainSecrets → ProbComp α) :
    (do let outputs ← ($ᵗ ChainSecrets); next (outputs)) =ᵈ
      (do let secret ← Keygen.sampleSecret; next secret) := by
  unfold Keygen.sampleSecret
  exact (EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel _ _ p).bind_left next

/-- The output-measure form of `evalDistEq_secrets_continuation`. -/
theorem evalDist_secrets_continuation {α : Type} [MeasurableSpace α]
    (next : ChainSecrets → ProbComp α) :
    𝒟[do let outputs ← ($ᵗ ChainSecrets); next (outputs)] =
      𝒟[do let secret ← Keygen.sampleSecret; next secret] :=
  (evalDistEq_secrets_continuation next).evalDist_eq

theorem evalDistEq_referenceOutputs (adversary : Adversary) :
    (do
      let parameterOutput ← ($ᵗ Digest : ProbComp Digest)
      let outputs ← ($ᵗ ChainSecrets)
      (simulateQ romImpl (gameAfterSecrets adversary (parameterOutput)
        (outputs))).run' ∅) =ᵈ
      (simulateQ romImpl (gameCore precomputedScheme adversary)).run' ∅ := by
  rw [gameCore_independent_eq, run'_lift_sample_bind]
  refine (evalDistEq_parameter_continuation fun parameter => do
      let outputs ← ($ᵗ ChainSecrets)
      (simulateQ romImpl (gameAfterSecrets adversary parameter (outputs))).run' ∅).trans
    (EvalDistEq.bind_right _ fun parameter => ?_)
  rw [run'_lift_sample_bind]
  exact evalDistEq_secrets_continuation fun secret =>
    (simulateQ romImpl (gameAfterSecrets adversary parameter secret)).run' ∅

theorem evalDist_referenceOutputs (adversary : Adversary) :
    𝒟[do
      let parameterOutput ← ($ᵗ Digest : ProbComp Digest)
      let outputs ← ($ᵗ ChainSecrets)
      (simulateQ romImpl (gameAfterSecrets adversary (parameterOutput)
        (outputs))).run' ∅] =
      𝒟[(simulateQ romImpl (gameCore precomputedScheme adversary)).run' ∅] :=
  (evalDistEq_referenceOutputs adversary).evalDist_eq

omit [Code] in
theorem worldHandler_randomOracle : worldHandler randomOracle = romImpl := rfl

theorem evalDistEq_independentTableGame_memo (adversary : Adversary) :
    independentTableGame (memoAdversary adversary) =ᵈ
      (simulateQ romImpl (gameCore precomputedScheme (memoAdversary adversary))).run' ∅ := by
  refine EvalDistEq.trans ?_ (evalDistEq_referenceOutputs _)
  unfold independentTableGame drawSigningMaterial
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun parameterOutput => EvalDistEq.bind_right _ fun outputs => ?_
  have h := evalDistEq_tableGameAfterSecrets_memo randomOracle adversary (parameterOutput) (outputs) ∅
  rw [worldHandler_randomOracle] at h
  simpa only [StateT.run'_eq, map_bind] using h.map Prod.fst

theorem evalDist_independentTableGame_memo (adversary : Adversary) :
    𝒟[independentTableGame (memoAdversary adversary)] =
      𝒟[(simulateQ romImpl (gameCore precomputedScheme (memoAdversary adversary))).run' ∅] :=
  (evalDistEq_independentTableGame_memo adversary).evalDist_eq

end Xmss.Generic.Seeded
