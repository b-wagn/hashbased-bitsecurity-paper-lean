import Xmss.Proof.TargetSum.EUFCMA.ReferenceHop
import Xmss.Proof.TargetSum.Direct.SeedGuessingExpected
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Refine the standard-unforgeability seed hop using the expected number of
seed-domain queries instead of the worst-case direct-query budget. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false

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
  unfold forgeAdvantage independentTableGame
  simp only [prEvent_eq_evalDist_singleton, evalDist_gameCore_deterministic_programmed,
    evalDist_programmedDeterministicGame_seed_last]
  change Pr{let x ← (Seeded.drawSigningMaterial >>= fun material => Generic.sampleMasterSeed >>= fun seed =>
      (simulateQ romImpl (tableGameAfterSecrets adversary (material.1)
        (material.2.1) material.2.2)).run'
        (Seeded.signingDerivationCache seed material.1 material.2.1 material.2.2))}[x = true] ≤
    Pr{let x ← (Seeded.drawSigningMaterial >>= fun material =>
      (simulateQ romImpl (tableGameAfterSecrets adversary (material.1)
        (material.2.1) material.2.2)).run' ∅)}[x = true] + _
  simp only [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' material, Pr{let x ← Seeded.drawSigningMaterial}[x = material] *
        (Pr{let x ← ((simulateQ romImpl (tableGameAfterSecrets adversary (material.1)
            (material.2.1) material.2.2)).run' ∅)}[x = true] +
          expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit)
            (tableGameAfterSecrets adversary (material.1) (material.2.1)
              material.2.2) ∅ / ((2 ^ 256 : Nat) : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro material
      apply mul_le_mul' le_rfl
      have h := probEvent_random_cache_change_derivationHit_le_expected
        (tableGameAfterSecrets adversary (material.1) (material.2.1) material.2.2)
        (fun seed => Seeded.signingDerivationCache seed material.1 material.2.1 material.2.2) ∅
        (fun seed => Seeded.signingDerivationCache_agreeOutside_derivationHit seed _ _ _) (fun value => value = true)
      simpa only [probEvent_eq_eq_probOutput, OracleComp.prEvent_bind_eq_tsum] using h
    _ = _ := by
      simp_rw [mul_add, div_eq_mul_inv, ← mul_assoc]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
      rfl

/-- info: 'Xmss.TargetSum.EUFCMA.Seeded.forgeAdvantage_deterministic_le_table_expectedSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forgeAdvantage_deterministic_le_table_expectedSeed

end Xmss.TargetSum.EUFCMA.Seeded
