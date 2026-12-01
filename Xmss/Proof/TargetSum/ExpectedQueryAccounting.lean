import Xmss.Proof.TargetSum.ExpectedQueryProjection
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Expected query costs can be split between a selected outer query and an auxiliary counter. -/

open OracleComp OracleSpec ENNReal

namespace Xmss.TargetSum

theorem expectedSimulatedQueryCount_simulate_le_accounting
    {Outer Inner α SourceState TargetState : Type}
    {outer : OracleSpec Outer} {inner : OracleSpec Inner}
    (source : QueryImpl outer (OracleComp inner))
    (impl : QueryImpl inner (StateT TargetState ProbComp))
    (tracked : QueryImpl outer (StateT SourceState ProbComp))
    (project : SourceState → TargetState)
    (hproject : ∀ input state, Prod.map id project <$> (tracked input).run state =
      (simulateQ impl (source input)).run (project state))
    (innerSelected : inner.Domain → Prop) [DecidablePred innerSelected]
    (outerSelected : outer.Domain → Prop) [DecidablePred outerSelected]
    (counter : SourceState → ℝ≥0∞)
    (hstep : ∀ input state,
      expectedSimulatedQueryCount impl innerSelected (source input) (project state) + counter state ≤
        (if outerSelected input then 1 else 0) +
          ∑' result, Pr{let x ← (tracked input).run state}[x = result] * counter result.2)
    (computation : OracleComp outer α) (state : SourceState) :
    expectedSimulatedQueryCount impl innerSelected (simulateQ source computation) (project state) +
        counter state ≤ expectedSimulatedQueryCount tracked outerSelected computation state +
      ∑' result, Pr{let x ← (simulateQ tracked computation).run state}[x = result] * counter result.2 := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value =>
      simp only [expectedSimulatedQueryCount_pure, simulateQ_pure, StateT.run_pure,
        OracleComp.tsum_prEvent_pure_mul, le_refl]
  | query_bind input next ih =>
      rw [expectedSimulatedQueryCount_query_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, expectedSimulatedQueryCount_bind,
        StateT.run_bind, OracleComp.tsum_prEvent_bind_mul]
      rw [← hproject input state, OracleComp.tsum_prEvent_map_mul]
      calc
        _ = (expectedSimulatedQueryCount impl innerSelected (source input) (project state) + counter state) +
            ∑' result, Pr{let x ← (tracked input).run state}[x = result] *
              expectedSimulatedQueryCount impl innerSelected (simulateQ source (next result.1))
                (project result.2) := by ac_rfl
        _ ≤ ((if outerSelected input then 1 else 0) +
            ∑' result, Pr{let x ← (tracked input).run state}[x = result] * counter result.2) +
            ∑' result, Pr{let x ← (tracked input).run state}[x = result] *
              expectedSimulatedQueryCount impl innerSelected (simulateQ source (next result.1))
                (project result.2) := add_le_add (hstep input state) le_rfl
        _ = (if outerSelected input then 1 else 0) +
            ∑' result, Pr{let x ← (tracked input).run state}[x = result] *
              (expectedSimulatedQueryCount impl innerSelected (simulateQ source (next result.1))
                (project result.2) + counter result.2) := by
          simp_rw [mul_add]
          rw [tsum_add]
          ac_rfl
        _ ≤ (if outerSelected input then 1 else 0) +
            ∑' result, Pr{let x ← (tracked input).run state}[x = result] *
              (expectedSimulatedQueryCount tracked outerSelected (next result.1) result.2 +
                ∑' final, Pr{let x ← (simulateQ tracked (next result.1)).run result.2}[x = final] *
                  counter final.2) := by
          apply add_le_add le_rfl
          exact tsum_le_tsum fun result => mul_le_mul' le_rfl (ih result.1 result.2)
        _ = _ := by
          simp_rw [mul_add]
          rw [tsum_add, add_assoc]

/-- info: 'Xmss.TargetSum.expectedSimulatedQueryCount_simulate_le_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expectedSimulatedQueryCount_simulate_le_accounting

end Xmss.TargetSum
