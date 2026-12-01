import Xmss.Proof.TargetSum.Deterministic.SelectedCostState
import Xmss.Proof.TargetSum.Direct.SeedGuessingExpected
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Selected hash-query counts pass through the memoized table-to-reference game hop.
The seed loss can consequently be measured in the same reference game as the other losses. -/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.TargetSum.Seeded

variable [Code]

attribute [local irreducible] Seeded.gameAfterSecrets

theorem evalDistEq_referenceOutputs_withState {State : Type}
    (hash : QueryImpl HashSpec (StateT State ProbComp)) (adversary : Adversary) (state : State) :
    (do
      let parameterOutput ← ($ᵗ Digest : ProbComp Digest)
      let outputs ← ($ᵗ Seeded.ChainSecrets)
      (simulateQ (Seeded.worldHandler hash) (Seeded.gameAfterSecrets adversary (parameterOutput)
        (outputs))).run state : ProbComp (Bool × State)) =ᵈ
      (simulateQ (Seeded.worldHandler hash) (gameCore precomputedScheme adversary)).run state := by
  rw [Seeded.gameCore_independent_eq, Seeded.worldHandler_sampling_bind]
  refine (Seeded.evalDistEq_parameter_continuation fun parameter => do
      let outputs ← ($ᵗ Seeded.ChainSecrets)
      (simulateQ (Seeded.worldHandler hash)
        (Seeded.gameAfterSecrets adversary parameter (outputs))).run state).trans
    (EvalDistEq.bind_right _ fun parameter => ?_)
  rw [Seeded.worldHandler_sampling_bind]
  exact Seeded.evalDistEq_secrets_continuation fun secret =>
    (simulateQ (Seeded.worldHandler hash) (Seeded.gameAfterSecrets adversary parameter secret)).run state

theorem evalDistEq_independentTableRun_memo {State : Type}
    (hash : QueryImpl HashSpec (StateT State ProbComp)) (adversary : Adversary) (state : State) :
    (do
      let material ← Seeded.drawSigningMaterial
      (simulateQ (Seeded.worldHandler hash) (Seeded.tableGameAfterSecrets (Seeded.memoAdversary adversary)
        (material.1) (material.2.1) material.2.2)).run state : ProbComp (Bool × State)) =ᵈ
      (simulateQ (Seeded.worldHandler hash)
        (gameCore precomputedScheme (Seeded.memoAdversary adversary))).run state := by
  refine EvalDistEq.trans ?_ (evalDistEq_referenceOutputs_withState hash _ state)
  unfold Seeded.drawSigningMaterial
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun parameterOutput => EvalDistEq.bind_right _ fun outputs => ?_
  exact Seeded.evalDistEq_tableGameAfterSecrets_memo hash adversary (parameterOutput) (outputs) state

theorem expectedTableSeedQueries_memo_eq_reference (adversary : Adversary) :
    expectedTableSeedQueries (Seeded.memoAdversary adversary) =
      expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit)
        (gameCore precomputedScheme (Seeded.memoAdversary adversary)) ∅ := by
  unfold expectedTableSeedQueries
  simp_rw [expectedQueries_eq_selectedCostWorld]
  rw [← OracleComp.tsum_prEvent_bind_mul]
  apply tsum_congr
  intro result
  rw [(evalDistEq_independentTableRun_memo (selectedCostHash MaySeedHit) adversary (∅, 0)).prEvent_eq
    (· = result)]

theorem forgeAdvantage_seeded_le_memo (adversary : Adversary) :
    forgeAdvantage Seeded.scheme adversary ≤ forgeAdvantage Seeded.scheme (Seeded.memoAdversary adversary) := by
  unfold forgeAdvantage
  rw [(EvalDistEq.of_evalDist_eq (Seeded.evalDist_gameCore_deterministic_programmed adversary)).prEvent_eq
      (· = true),
    (EvalDistEq.of_evalDist_eq
      (Seeded.evalDist_gameCore_deterministic_programmed (Seeded.memoAdversary adversary))).prEvent_eq
      (· = true)]
  unfold Seeded.programmedDeterministicGame
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun parameterOutput => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun outputs => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun randomizers => ?_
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
        (Seeded.evalDistEq_independentTableGame_memo adversary).prEvent_eq (· = true)]
      rfl

/-- info: 'Xmss.TargetSum.Seeded.forgeAdvantage_deterministic_le_reference_expectedReferenceSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forgeAdvantage_deterministic_le_reference_expectedReferenceSeed

end Xmss.TargetSum.Seeded
