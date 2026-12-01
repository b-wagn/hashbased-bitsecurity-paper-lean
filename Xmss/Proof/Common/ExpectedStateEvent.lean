import Xmss.Proof.Common.ExpectedQueryCount

/-! A state event whose one-step probability is small is charged to the expected number of
queries that can create it. The interpretation and all subsequent queries may be adaptive. -/

open OracleSpec OracleComp ENNReal

namespace Xmss

/-- Expected one-step growth suffices; individual answers may increase the resource by more
than the charged rate. This supports potentials for delayed collision detection. -/
theorem expectedResource_le_initial_add_rate_mul_expectedQueryCount
    {ι : Type} {spec : OracleSpec ι} {α state : Type}
    (implementation : QueryImpl spec (StateT state ProbComp))
    (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (resource : state → ℝ≥0∞) (rate : ℝ≥0∞)
    (hstep : ∀ input initialState,
      (∑' result, Pr{let x ← (implementation input).run initialState}[x = result] * resource result.2) ≤
        resource initialState + if predicate input then rate else 0)
    (computation : OracleComp spec α) (initialState : state) :
    (∑' result, Pr{let x ← (simulateQ implementation computation).run initialState}[x = result] *
      resource result.2) ≤
      resource initialState + rate *
        expectedSimulatedQueryCount implementation predicate computation initialState := by
  induction computation using OracleComp.inductionOn generalizing initialState with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, OracleComp.tsum_prEvent_pure_mul]
      exact le_self_add
  | query_bind input next ih =>
      rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, OracleComp.tsum_prEvent_bind_mul,
        expectedSimulatedQueryCount_query_bind]
      calc
        _ ≤ ∑' result, Pr{let x ← (implementation input).run initialState}[x = result] *
            (resource result.2 + rate *
              expectedSimulatedQueryCount implementation predicate (next result.1) result.2) := by
          apply tsum_le_tsum
          intro result
          beta_reduce
          exact mul_le_mul' le_rfl (ih result.1 result.2)
        _ = (∑' result, Pr{let x ← (implementation input).run initialState}[x = result] * resource result.2) +
            rate * ∑' result, Pr{let x ← (implementation input).run initialState}[x = result] *
              expectedSimulatedQueryCount implementation predicate (next result.1) result.2 := by
          simp_rw [mul_add, mul_left_comm _ rate]
          rw [tsum_add, ENNReal.tsum_mul_left]
        _ ≤ (resource initialState + if predicate input then rate else 0) +
            rate * ∑' result, Pr{let x ← (implementation input).run initialState}[x = result] *
              expectedSimulatedQueryCount implementation predicate (next result.1) result.2 :=
          add_le_add (hstep input initialState) le_rfl
        _ = _ := by split_ifs <;> simp [mul_add, add_assoc]

theorem probEvent_state_le_initial_add_expectedQueryCount
    {ι : Type} {spec : OracleSpec ι} {α state : Type}
    (implementation : QueryImpl spec (StateT state ProbComp))
    (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (event : state → Prop) [DecidablePred event] (rate : ℝ≥0∞)
    (hstep : ∀ input initialState, ¬event initialState →
      Pr{let result ← (implementation input).run initialState}[event result.2] ≤
        if predicate input then rate else 0)
    (computation : OracleComp spec α) (initialState : state) :
    Pr{let result ← (simulateQ implementation computation).run initialState}[event result.2] ≤
      (if event initialState then 1 else 0) +
        rate * expectedSimulatedQueryCount implementation predicate computation initialState := by
  induction computation using OracleComp.inductionOn generalizing initialState with
  | pure value => simp [simulateQ_pure, prEvent_pure]
  | query_bind input next ih =>
      by_cases hinitial : event initialState
      · simp only [ite_eq_left hinitial]
        exact le_add_right (prEvent_le_one _)
      · simp only [ite_eq_right hinitial, zero_add]
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          OracleComp.prEvent_bind_eq_tsum, expectedSimulatedQueryCount_query_bind]
        calc
          _ ≤ ∑' result, Pr{let x ← (implementation input).run initialState}[x = result] *
              ((if event result.2 then 1 else 0) + rate *
                expectedSimulatedQueryCount implementation predicate (next result.1) result.2) := by
            apply tsum_le_tsum
            intro result
            beta_reduce
            exact mul_le_mul' le_rfl (ih result.1 result.2)
          _ = Pr{let result ← (implementation input).run initialState}[event result.2] +
              rate * ∑' result, Pr{let x ← (implementation input).run initialState}[x = result] *
                expectedSimulatedQueryCount implementation predicate (next result.1) result.2 := by
            simp_rw [mul_add, mul_left_comm _ rate]
            rw [tsum_add, ENNReal.tsum_mul_left, OracleComp.prEvent_eq_tsum_ite]
            congr 1
            apply tsum_congr
            intro result
            split_ifs <;> simp
          _ ≤ (if predicate input then rate else 0) +
              rate * ∑' result, Pr{let x ← (implementation input).run initialState}[x = result] *
                expectedSimulatedQueryCount implementation predicate (next result.1) result.2 :=
            add_le_add (hstep input initialState hinitial) le_rfl
          _ = _ := by split_ifs <;> simp [mul_add]

end Xmss
