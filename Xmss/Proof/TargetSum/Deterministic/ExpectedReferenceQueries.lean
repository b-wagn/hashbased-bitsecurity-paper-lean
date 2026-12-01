import Xmss.Proof.TargetSum.Deterministic.SelectedCostState
import Xmss.Proof.TargetSum.Direct.SeedGuessingExpected
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Selected hash-query counts pass through the memoized table-to-reference game hop.
The seed loss can consequently be measured in the same reference game as the other losses. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false

open Xmss.Generic

namespace Xmss.TargetSum.Seeded

variable [Code]

attribute [local irreducible] Seeded.gameAfterSecrets

theorem evalDist_referenceOutputs_withState {State : Type}
    (hash : QueryImpl HashSpec (StateT State ProbComp)) (adversary : Adversary) (state : State) :
    𝒟[do
      let parameterOutput ← ($ᵗ Digest : ProbComp Digest)
      let outputs ← ($ᵗ Seeded.ChainSecrets)
      (simulateQ (Seeded.worldHandler hash) (Seeded.gameAfterSecrets adversary (parameterOutput)
        (outputs))).run state] =
      𝒟[(simulateQ (Seeded.worldHandler hash) (gameCore precomputedScheme adversary)).run state] := by
  rw [Seeded.gameCore_independent_eq, Seeded.worldHandler_sampling_bind]
  trans 𝒟[do
    let parameter ← Keygen.samplePublicParameter
    let outputs ← ($ᵗ Seeded.ChainSecrets)
    (simulateQ (Seeded.worldHandler hash) (Seeded.gameAfterSecrets adversary parameter (outputs))).run state]
  · exact Seeded.evalDist_parameter_continuation fun parameter => do
      let outputs ← ($ᵗ Seeded.ChainSecrets)
      (simulateQ (Seeded.worldHandler hash) (Seeded.gameAfterSecrets adversary parameter (outputs))).run state
  apply OracleComp.DeferredSampling.evalDist_bind_congr_left
  intro parameter
  rw [Seeded.worldHandler_sampling_bind]
  exact Seeded.evalDist_secrets_continuation fun secret =>
    (simulateQ (Seeded.worldHandler hash) (Seeded.gameAfterSecrets adversary parameter secret)).run state

theorem evalDist_independentTableRun_memo {State : Type}
    (hash : QueryImpl HashSpec (StateT State ProbComp)) (adversary : Adversary) (state : State) :
    𝒟[do
      let material ← Seeded.drawSigningMaterial
      (simulateQ (Seeded.worldHandler hash) (Seeded.tableGameAfterSecrets (Seeded.memoAdversary adversary)
        (material.1) (material.2.1) material.2.2)).run state] =
      𝒟[(simulateQ (Seeded.worldHandler hash) (gameCore precomputedScheme (Seeded.memoAdversary adversary))).run state] := by
  rw [← evalDist_referenceOutputs_withState hash]
  unfold Seeded.drawSigningMaterial
  simp only [bind_assoc, pure_bind]
  apply OracleComp.DeferredSampling.evalDist_bind_congr_left
  intro parameterOutput
  apply OracleComp.DeferredSampling.evalDist_bind_congr_left
  intro outputs
  exact Seeded.evalDist_tableGameAfterSecrets_memo hash adversary (parameterOutput) (outputs) state

theorem expectedTableSeedQueries_memo_eq_reference (adversary : Adversary) :
    expectedTableSeedQueries (Seeded.memoAdversary adversary) =
      expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit)
        (gameCore precomputedScheme (Seeded.memoAdversary adversary)) ∅ := by
  unfold expectedTableSeedQueries
  simp_rw [expectedQueries_eq_selectedCostWorld]
  rw [← OracleComp.tsum_prEvent_bind_mul]
  apply tsum_congr
  intro result
  rw [probOutput_congr rfl (evalDist_independentTableRun_memo (selectedCostHash MaySeedHit) adversary (∅, 0))]

theorem forgeAdvantage_seeded_le_memo (adversary : Adversary) :
    forgeAdvantage Seeded.scheme adversary ≤ forgeAdvantage Seeded.scheme (Seeded.memoAdversary adversary) := by
  unfold forgeAdvantage
  rw [probOutput_congr rfl (Seeded.evalDist_gameCore_deterministic_programmed adversary),
    probOutput_congr rfl (Seeded.evalDist_gameCore_deterministic_programmed (Seeded.memoAdversary adversary))]
  unfold Seeded.programmedDeterministicGame
  apply probOutput_bind_mono
  intro seed _
  apply probOutput_bind_mono
  intro parameterOutput _
  apply probOutput_bind_mono
  intro outputs _
  apply probOutput_bind_mono
  intro randomizers _
  exact Seeded.prob_tableGameAfterSecrets_le_memo adversary (parameterOutput) (outputs)
    randomizers (Seeded.signingDerivationCache seed parameterOutput outputs randomizers)

theorem forgeAdvantage_deterministic_le_reference_expectedReferenceSeed (adversary : Adversary) :
    forgeAdvantage Seeded.scheme adversary ≤ forgeAdvantage precomputedScheme (Seeded.memoAdversary adversary) +
      expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit)
        (gameCore precomputedScheme (Seeded.memoAdversary adversary)) ∅ / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  calc
    _ ≤ forgeAdvantage Seeded.scheme (Seeded.memoAdversary adversary) := forgeAdvantage_seeded_le_memo adversary
    _ ≤ Pr{let x ← Seeded.independentTableGame (Seeded.memoAdversary adversary)}[x = true] +
        expectedTableSeedQueries (Seeded.memoAdversary adversary) / ((2 ^ 256 : Nat) : ℝ≥0∞) :=
      forgeAdvantage_deterministic_le_table_expectedSeed (Seeded.memoAdversary adversary)
    _ = _ := by
      rw [expectedTableSeedQueries_memo_eq_reference,
        probOutput_congr rfl (Seeded.evalDist_independentTableGame_memo adversary)]
      rfl

/-- info: 'Xmss.TargetSum.Seeded.forgeAdvantage_deterministic_le_reference_expectedReferenceSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forgeAdvantage_deterministic_le_reference_expectedReferenceSeed

end Xmss.TargetSum.Seeded
