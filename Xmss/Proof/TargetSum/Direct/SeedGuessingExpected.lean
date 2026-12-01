import Xmss.Proof.Generic.Direct.SeedGuessing
import Xmss.Proof.TargetSum.Seeded.ExpectedHashTrace
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Seed guessing is charged to the expected number of seed-derivation-tag queries,
with no charge for encoding, chain, or Merkle queries. The refinement does not require
a syntactic query bound. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false

open Xmss.Generic

namespace Xmss.TargetSum.Seeded

variable [Code]

open scoped Classical in
omit [Code] in
theorem probOutput_stopBefore_derivationHit_le_expected {α : Type}
    (computation : OracleComp OracleWorld α) (cache : QueryCache HashSpec) :
    Pr{let x ← (Generic.sampleMasterSeed >>= fun seed =>
      (simulateQ romImpl (Seeded.stopBefore (Seeded.hashBad (Seeded.DerivationHit seed)) computation)).run' cache)}[x = none] ≤
      expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit) computation cache /
        ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  let trace := (simulateQ romImpl (Seeded.traceHashes computation)).run' cache
  calc
    _ = Pr{let x ← (Generic.sampleMasterSeed >>= fun seed =>
        (fun result => decide (Seeded.TraceHits (Seeded.DerivationHit seed) result.2)) <$> trace)}[x = true] := by
      simp only [OracleComp.prEvent_bind_eq_tsum, Seeded.probOutput_stopBefore_none, prEvent_map, decide_eq_true_eq]
      rfl
    _ = Pr{let x ← (trace >>= fun result =>
        (fun seed => decide (Seeded.TraceHits (Seeded.DerivationHit seed) result.2)) <$> Generic.sampleMasterSeed)}[x = true] := by
      simp only [← bind_pure_comp]
      exact OracleComp.prEvent_bind_bind_swap _ _ _ _
    _ ≤ ∑' result, Pr{let x ← trace}[x = result] *
        (((result.2.filter (fun input => decide (MaySeedHit input))).length : ℝ≥0∞) /
          ((2 ^ 256 : Nat) : ℝ≥0∞)) := by
      rw [← probEvent_eq_eq_probOutput, OracleComp.prEvent_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum
      intro result
      apply mul_le_mul' le_rfl
      simpa only [prEvent_map, Function.comp_def, decide_eq_true_eq] using
        Seeded.probEvent_traceHits_derivationHit_le result.2
    _ = _ := by
      rw [expectedHashQueries_eq_filtered_trace]
      simp_rw [div_eq_mul_inv, ← mul_assoc]
      rw [ENNReal.tsum_mul_right]

open scoped Classical in
omit [Code] in
theorem probEvent_random_cache_change_derivationHit_le_expected {α : Type}
    (computation : OracleComp OracleWorld α)
    (initial : MasterSeed → QueryCache HashSpec) (cache : QueryCache HashSpec)
    (hagree : ∀ seed, Seeded.AgreeOutside (Seeded.DerivationHit seed) (initial seed) cache) (event : α → Prop) :
    Pr{let x ← Generic.sampleMasterSeed >>= fun seed => (simulateQ romImpl computation).run' (initial seed)}[event x] ≤
      Pr{let x ← (simulateQ romImpl computation).run' cache}[event x] +
        expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit) computation cache /
          ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  let stopped := fun seed =>
    (simulateQ romImpl (Seeded.stopBefore (Seeded.hashBad (Seeded.DerivationHit seed)) computation)).run' cache
  calc
    _ ≤ Pr{let x ← Generic.sampleMasterSeed >>= fun _ => (simulateQ romImpl computation).run' cache}[event x] +
        Pr{let x ← Generic.sampleMasterSeed >>= stopped}[x = none] := by
      simp only [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun seed =>
        (mul_le_mul' le_rfl (Seeded.probEvent_cache_change_le (Seeded.DerivationHit seed)
          computation (initial seed) cache (hagree seed) event)).trans_eq (mul_add ..)
    _ ≤ _ := by
      simpa [stopped] using add_le_add (le_refl (Pr{let x ← (simulateQ romImpl computation).run' cache}[event x]))
        (probOutput_stopBefore_derivationHit_le_expected computation cache)

noncomputable def expectedTableSeedQueries (adversary : Adversary) : ℝ≥0∞ :=
  ∑' material, Pr{let x ← Seeded.drawSigningMaterial}[x = material] *
    expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit)
      (Seeded.tableGameAfterSecrets adversary (material.1) (material.2.1) material.2.2) ∅

theorem forgeAdvantage_deterministic_le_table_expectedSeed (adversary : Adversary) :
    forgeAdvantage Seeded.scheme adversary ≤ Pr{let x ← Seeded.independentTableGame adversary}[x = true] +
      expectedTableSeedQueries adversary / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  unfold forgeAdvantage Seeded.independentTableGame
  simp only [prEvent_eq_evalDist_singleton, Seeded.evalDist_gameCore_deterministic_programmed,
    Seeded.evalDist_programmedDeterministicGame_seed_last]
  change Pr{let x ← (Seeded.drawSigningMaterial >>= fun material => Generic.sampleMasterSeed >>= fun seed =>
      (simulateQ romImpl (Seeded.tableGameAfterSecrets adversary (material.1)
        (material.2.1) material.2.2)).run'
        (Seeded.signingDerivationCache seed material.1 material.2.1 material.2.2))}[x = true] ≤
    Pr{let x ← (Seeded.drawSigningMaterial >>= fun material =>
      (simulateQ romImpl (Seeded.tableGameAfterSecrets adversary (material.1)
        (material.2.1) material.2.2)).run' ∅)}[x = true] + _
  simp only [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' material, Pr{let x ← Seeded.drawSigningMaterial}[x = material] *
        (Pr{let x ← ((simulateQ romImpl (Seeded.tableGameAfterSecrets adversary (material.1)
            (material.2.1) material.2.2)).run' ∅)}[x = true] +
          expectedSimulatedQueryCount romImpl (Seeded.hashBad MaySeedHit)
            (Seeded.tableGameAfterSecrets adversary (material.1) (material.2.1)
              material.2.2) ∅ / ((2 ^ 256 : Nat) : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro material
      apply mul_le_mul' le_rfl
      have h := probEvent_random_cache_change_derivationHit_le_expected
        (Seeded.tableGameAfterSecrets adversary (material.1) (material.2.1) material.2.2)
        (fun seed => Seeded.signingDerivationCache seed material.1 material.2.1 material.2.2) ∅
        (fun seed => Seeded.signingDerivationCache_agreeOutside_derivationHit seed _ _ _) (fun value => value = true)
      simpa only [probEvent_eq_eq_probOutput, OracleComp.prEvent_bind_eq_tsum] using h
    _ = _ := by
      simp_rw [mul_add, div_eq_mul_inv, ← mul_assoc]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
      rfl

end Xmss.TargetSum.Seeded
