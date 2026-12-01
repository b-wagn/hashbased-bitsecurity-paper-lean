import Xmss.Proof.TargetSum.FirstLaneChainExpected
import Xmss.Proof.Generic.FirstLaneHazardEnforcement
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! Expected hazard counts are observable trace quantities, and enforcement only removes
hazards. These identities let the expected first-lane bound pass through existing couplings. -/

open OracleComp OracleSpec ENNReal

set_option maxRecDepth 1000

open Xmss.Generic

namespace Xmss.TargetSum.FirstLaneOracleSimulation

variable [Code]

variable {Index : Type} [Fintype Index] [DecidableEq Index]

omit [Fintype Index] [DecidableEq Index] in
omit [Code] in
theorem hazardCount_traceFragment (input : (FirstLaneOracleSimulation.World Index).Domain)
    (output : (FirstLaneOracleSimulation.World Index).Range input) :
    FirstLaneOracleSimulation.hazardCount (FirstLaneOracleSimulation.traceFragment input output) = if FirstLaneOracleSimulation.IsHazardQuery input then 1 else 0 := by
  cases input <;> simp [FirstLaneOracleSimulation.traceFragment, FirstLaneOracleSimulation.hazardCount, FirstLaneOracleSimulation.IsHazardQuery]

omit [Fintype Index] [DecidableEq Index] in
omit [Code] in
theorem expectedHazardQueries_eq_trace (table : Index → Digest)
    (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedSimulatedQueryCount (eagerUnitImpl table) FirstLaneOracleSimulation.IsHazardQuery computation () =
      ∑' result, Pr{let x ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) computation).run}[x = result] *
        (FirstLaneOracleSimulation.hazardCount result.2 : ℝ≥0∞) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      simp only [simulateQ_pure, WriterT.run_pure, OracleComp.tsum_prEvent_pure_mul]
      simp [FirstLaneOracleSimulation.hazardCount]
  | query_bind input next ih =>
      rw [expected_eagerUnit_query_bind, FirstLaneOracleSimulation.eagerTrace_query_bind_run, OracleComp.tsum_prEvent_bind_mul]
      simp only [bind_pure_comp, OracleComp.tsum_prEvent_map_mul, FirstLaneOracleSimulation.hazardCount_append,
        hazardCount_traceFragment, Nat.cast_add]
      have htail (output : (FirstLaneOracleSimulation.World Index).Range input) :
          (∑' result, Pr{let x ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (next output)).run}[x = result] *
            (((if FirstLaneOracleSimulation.IsHazardQuery input then 1 else 0 : ℕ) : ℝ≥0∞) +
              (FirstLaneOracleSimulation.hazardCount result.2 : ℝ≥0∞))) =
            (if FirstLaneOracleSimulation.IsHazardQuery input then 1 else 0) +
              expectedSimulatedQueryCount (eagerUnitImpl table) FirstLaneOracleSimulation.IsHazardQuery (next output) () := by
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        simpa only [one_mul, ih] using expected_affine
          ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (next output)).run)
          (if FirstLaneOracleSimulation.IsHazardQuery input then 1 else 0) 1 (fun result => (FirstLaneOracleSimulation.hazardCount result.2 : ℝ≥0∞))
      simp_rw [htail]
      symm
      simpa only [one_mul] using (expected_affine (FirstLaneOracleSimulation.eagerImpl table input)
        (if FirstLaneOracleSimulation.IsHazardQuery input then 1 else 0) 1
        (fun output => expectedSimulatedQueryCount (eagerUnitImpl table) FirstLaneOracleSimulation.IsHazardQuery (next output) ()))

omit [Code] in
theorem expectedEagerHazardQueries_eq_trace (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedEagerQueryCount FirstLaneOracleSimulation.IsHazardQuery computation =
      ∑' result, Pr{let x ← FirstLaneOracleSimulation.eagerExperiment computation}[x = result] * (FirstLaneOracleSimulation.hazardCount result.2.2 : ℝ≥0∞) := by
  simp only [FirstLaneOracleSimulation.eagerExperiment, OracleComp.tsum_prEvent_bind_mul, bind_pure_comp,
    OracleComp.tsum_prEvent_map_mul, expectedEagerQueryCount, expectedHazardQueries_eq_trace]

omit [Fintype Index] [DecidableEq Index] in
omit [Code] in
theorem hazardCount_enforceHazardTrace (fuel : ℕ) (trace : FirstLaneOracleSimulation.ActionTrace Index) :
    FirstLaneOracleSimulation.hazardCount (FirstLaneOracleSimulation.enforceHazardTrace fuel trace) = min fuel (FirstLaneOracleSimulation.hazardCount trace) := by
  induction trace generalizing fuel with
  | nil => simp [FirstLaneOracleSimulation.hazardCount, FirstLaneOracleSimulation.enforceHazardTrace]
  | cons action trace ih =>
      cases action with
      | encoding action =>
          cases action <;> cases fuel <;>
            simp [FirstLaneOracleSimulation.hazardCount, FirstLaneOracleSimulation.enforceHazardTrace, ih, Nat.succ_min_succ]
      | chain action =>
          cases action <;> cases fuel <;>
            simp [FirstLaneOracleSimulation.hazardCount, FirstLaneOracleSimulation.enforceHazardTrace, ih, Nat.succ_min_succ]

omit [Code] in
theorem expectedEagerHazardQueries_enforce_eq (fuel : ℕ)
    (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedEagerQueryCount FirstLaneOracleSimulation.IsHazardQuery (FirstLaneOracleSimulation.enforceHazardBound fuel computation) =
      ∑' result, Pr{let x ← FirstLaneOracleSimulation.eagerExperiment computation}[x = result] *
        ((min fuel (FirstLaneOracleSimulation.hazardCount result.2.2) : ℕ) : ℝ≥0∞) := by
  rw [expectedEagerHazardQueries_eq_trace, FirstLaneOracleSimulation.eagerExperiment_enforceHazardBound_eq_map,
    OracleComp.tsum_prEvent_map_mul]
  simp only [FirstLaneOracleSimulation.enforceEagerResult, hazardCount_enforceHazardTrace]

/-- info: 'Xmss.TargetSum.FirstLaneOracleSimulation.expectedEagerHazardQueries_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expectedEagerHazardQueries_eq_trace

end Xmss.TargetSum.FirstLaneOracleSimulation
