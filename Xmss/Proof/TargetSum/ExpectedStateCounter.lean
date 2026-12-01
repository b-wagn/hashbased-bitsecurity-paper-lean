import Xmss.Proof.TargetSum.ExpectedCountedQueries
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! A state counter incremented on exactly the selected queries has the same expected
increase as the recursive query count. Only supported handler outcomes are required. -/

open OracleComp OracleSpec ENNReal

namespace Xmss.TargetSum

theorem expectedStateCounter_eq_initial_add_queries
    {Index α State : Type} {spec : OracleSpec Index}
    (impl : QueryImpl spec (StateT State ProbComp)) (selected : spec.Domain → Prop) [DecidablePred selected]
    (counter : State → Nat)
    (hstep : ∀ input state result, result ∈ support ((impl input).run state) →
      counter result.2 = counter state + if selected input then 1 else 0)
    (computation : OracleComp spec α) (state : State) :
    (∑' result, Pr{let x ← (simulateQ impl computation).run state}[x = result] * (counter result.2 : ℝ≥0∞)) =
      (counter state : ℝ≥0∞) + expectedSimulatedQueryCount impl selected computation state := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, OracleComp.tsum_prEvent_pure_mul]
      simp
  | query_bind input next ih =>
      have hhead : (∑' head, Pr{let x ← (impl input).run state}[x = head] * (counter head.2 : ℝ≥0∞)) =
          (counter state : ℝ≥0∞) + if selected input then 1 else 0 := by
        calc
          _ = ∑' head, Pr{let x ← (impl input).run state}[x = head] *
              ((counter state : ℝ≥0∞) + if selected input then 1 else 0) := by
            apply tsum_congr
            intro head
            by_cases hhead : head ∈ support ((impl input).run state)
            · rw [hstep input state head hhead, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            · rw [(prEvent_eq_zero_of_not_mem_support _) hhead, zero_mul, zero_mul]
          _ = _ := by
            rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OracleComp.tsum_prEvent_bind_mul,
        expectedSimulatedQueryCount_query_bind]
      simp_rw [ih, mul_add]
      rw [ENNReal.tsum_add, hhead, add_assoc]

/-- info: 'Xmss.TargetSum.expectedStateCounter_eq_initial_add_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expectedStateCounter_eq_initial_add_queries

end Xmss.TargetSum
