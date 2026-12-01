import Xmss.Proof.TargetSum.EUFCMA.ReferenceHop
import Xmss.Proof.TargetSum.Direct.SeedGuessingExpected
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Refine the standard-unforgeability seed hop using the expected number of
seed-domain queries instead of the worst-case direct-query budget. -/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA.Seeded
open Xmss.EUFCMA

open Xmss.Generic.Seeded Xmss.TargetSum.Seeded

noncomputable def expectedTableSeedQueries (adversary : Adversary) : ℝ≥0∞ :=
  ∑' material, Pr{let x ← Seeded.drawSigningMaterial}[x = material] *
    expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit)
      (tableGameAfterSecrets adversary (material.1) (material.2.1) material.2.2) ∅

theorem forgeAdvantage_deterministic_le_table_expectedSeed (adversary : Adversary) :
    forgeAdvantage Seeded.scheme adversary ≤ Pr{let x ← independentTableGame adversary}[x = true] +
      expectedTableSeedQueries adversary / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  rw [forgeAdvantage,
    (EvalDistEq.of_evalDist_eq (evalDist_gameCore_deterministic_programmed adversary)).prEvent_eq
      (· = true),
    (EvalDistEq.of_evalDist_eq (evalDist_programmedDeterministicGame_seed_last adversary)).prEvent_eq
      (· = true)]
  unfold independentTableGame
  simp only [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' material, Pr{let x ← Seeded.drawSigningMaterial}[x = material] *
        (Pr{let x ← ((simulateQ romImpl (tableGameAfterSecrets adversary (material.1)
            (material.2.1) material.2.2)).run' ∅)}[x = true] +
          expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit)
            (tableGameAfterSecrets adversary (material.1) (material.2.1)
              material.2.2) ∅ / ((2 ^ 256 : Nat) : ℝ≥0∞)) := by
      refine tsum_le_tsum fun material => ?_
      apply mul_le_mul' le_rfl
      have h := probEvent_random_cache_change_derivationHit_le_expected
        (tableGameAfterSecrets adversary (material.1) (material.2.1) material.2.2)
        (fun seed => Seeded.signingDerivationCache seed material.1 material.2.1 material.2.2) ∅
        (fun seed => Seeded.signingDerivationCache_agreeOutside_derivationHit seed _ _ _) (fun value => value = true)
      simpa only [OracleComp.prEvent_bind_eq_tsum] using h
    _ = _ := by
      simp_rw [mul_add, div_eq_mul_inv, ← mul_assoc]
      rw [tsum_add, ENNReal.tsum_mul_right, expectedTableSeedQueries]

/-- info: 'Xmss.TargetSum.EUFCMA.Seeded.forgeAdvantage_deterministic_le_table_expectedSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forgeAdvantage_deterministic_le_table_expectedSeed

end Xmss.TargetSum.EUFCMA.Seeded
