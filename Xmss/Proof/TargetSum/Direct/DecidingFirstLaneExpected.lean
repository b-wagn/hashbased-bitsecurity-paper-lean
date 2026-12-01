import Xmss.Proof.TargetSum.FirstLaneExpectedTrace
import Xmss.Proof.Generic.Direct.DecidingFirstLaneBridge
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! Carry the expected first-lane estimate through the existing key-generation and prefix
couplings, up to the original winning event in the reference game. -/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1000

open Xmss.Generic

namespace Xmss.TargetSum.Deciding

variable [Code]

open CappedExecution FirstLaneOracleSimulation

noncomputable def expectedCoupledHazards (fuel : ℕ)
    (body : CappedExecution.ProgrammedGlobalChainKeygenView →
      OracleComp CappedExecution.GlobalFirstLaneWorld α) : ℝ≥0∞ :=
  ∑' result, Pr{let x ← Deciding.coupledFirstLaneProgram body}[x = result] *
    ((min fuel (FirstLaneOracleSimulation.hazardCount result.2.2) : ℕ) : ℝ≥0∞)

theorem eager_enforcedHit_probability_le_expected (fuel : ℕ)
    (computation : OracleComp CappedExecution.GlobalFirstLaneWorld α) :
    Pr{let result ← FirstLaneOracleSimulation.eagerExperiment computation}[FirstLaneOracleSimulation.CombinedHit result.1 (FirstLaneOracleSimulation.enforceHazardTrace fuel result.2.2)] ≤
      ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
        expectedEagerQueryCount FirstLaneOracleSimulation.IsHazardQuery (FirstLaneOracleSimulation.enforceHazardBound fuel computation) := by
  calc
    _ = Pr{let x ← FirstLaneOracleSimulation.enforceEagerResult fuel <$> FirstLaneOracleSimulation.eagerExperiment computation}[FirstLaneOracleSimulation.ExperimentHit x] := by
      rw [prEvent_map]
      rfl
    _ = Pr{let x ← FirstLaneOracleSimulation.eagerExperiment (FirstLaneOracleSimulation.enforceHazardBound fuel computation)}[FirstLaneOracleSimulation.ExperimentHit x] := by
      rw [FirstLaneOracleSimulation.eagerExperiment_enforceHazardBound_eq_map]
    _ ≤ _ := combinedHit_eager_probability_le_expected fuel
      (FirstLaneOracleSimulation.enforceHazardBound fuel computation) (FirstLaneOracleSimulation.enforceHazardBound_isHazardQueryBoundP fuel computation)

theorem expectedCoupledHazards_eq_public (fuel : ℕ)
    (body : CappedExecution.ProgrammedGlobalChainKeygenView →
      OracleComp CappedExecution.GlobalFirstLaneWorld α) :
    expectedCoupledHazards fuel body =
      expectedEagerQueryCount FirstLaneOracleSimulation.IsHazardQuery (FirstLaneOracleSimulation.enforceHazardBound fuel (Deciding.publicFirstLaneProgram body)) := by
  rw [expectedEagerHazardQueries_enforce_eq]
  calc
    _ = ∑' result, Pr{let x ← Deciding.coupledFirstLaneProjection <$> Deciding.coupledFirstLaneProgram body}[x = result] *
        ((min fuel (FirstLaneOracleSimulation.hazardCount result.2.2) : ℕ) : ℝ≥0∞) := by
      rw [OracleComp.tsum_prEvent_map_mul]
      rfl
    _ = _ := by
      apply tsum_congr
      intro result
      rw [probOutput_congr rfl (Deciding.evalDist_coupledFirstLaneProgram_projection body)]

theorem expectedCoupledHazards_le (fuel : ℕ)
    (body : CappedExecution.ProgrammedGlobalChainKeygenView →
      OracleComp CappedExecution.GlobalFirstLaneWorld α) : expectedCoupledHazards fuel body ≤ fuel := by
  unfold expectedCoupledHazards
  calc
    _ ≤ ∑' result, Pr{let x ← Deciding.coupledFirstLaneProgram body}[x = result] * (fuel : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro result
      gcongr
      exact min_le_left _ _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl).trans_eq (one_mul _)

theorem coupled_enforcedHit_probability_le_expected (fuel : ℕ)
    (body : CappedExecution.ProgrammedGlobalChainKeygenView →
      OracleComp CappedExecution.GlobalFirstLaneWorld α) :
    Pr{let result ← Deciding.coupledFirstLaneProgram body}[FirstLaneOracleSimulation.CombinedHit result.1.2 (FirstLaneOracleSimulation.enforceHazardTrace fuel result.2.2)] ≤
      ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * expectedCoupledHazards fuel body := by
  rw [expectedCoupledHazards_eq_public]
  calc
    _ = Pr{let result ← Deciding.coupledFirstLaneProjection <$> Deciding.coupledFirstLaneProgram body}[FirstLaneOracleSimulation.CombinedHit result.1 (FirstLaneOracleSimulation.enforceHazardTrace fuel result.2.2)] := by
      rw [prEvent_map]
      rfl
    _ = Pr{let result ← FirstLaneOracleSimulation.eagerExperiment (Deciding.publicFirstLaneProgram body)}[FirstLaneOracleSimulation.CombinedHit result.1 (FirstLaneOracleSimulation.enforceHazardTrace fuel result.2.2)] :=
      CappedExecution.probEvent_eq_of_evalDist_eq _ (Deciding.evalDist_coupledFirstLaneProgram_projection body)
    _ ≤ _ := eager_enforcedHit_probability_le_expected fuel (Deciding.publicFirstLaneProgram body)

end Xmss.TargetSum.Deciding
