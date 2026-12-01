import Xmss.Proof.TargetSum.EncodingMonitorExpectedRisk
import Xmss.Proof.Generic.FirstLaneEagerBound
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! Bound the encoding component of the first lane by its actual expected query count. -/

open OracleComp OracleSpec ENNReal

set_option maxRecDepth 1000

open Xmss.Generic

namespace Xmss.TargetSum.CappedEncodingMonitor

variable [Code]

inductive RiskState where
  | active (state : EncodingMonitor.State)
  | disabled
  | hit

noncomputable def RiskState.resource : RiskState → ℝ≥0∞
  | .active state => CappedEncodingMonitor.State.pendingRisk state
  | .disabled => 0
  | .hit => 1

noncomputable def RiskState.step : RiskState → EncodingMonitor.ObservedAction → RiskState
  | .active state, action => match CappedEncodingMonitor.State.applyObserved state action with
      | none => .disabled
      | some (next, wasHit) => if wasHit then .hit else .active next
  | .disabled, _ => .disabled
  | .hit, _ => .hit

noncomputable def RiskState.run (state : RiskState) (actions : EncodingActionTrace) : RiskState :=
  actions.foldl RiskState.step state

theorem RiskState.resource_step_active (state : EncodingMonitor.State)
    (action : EncodingMonitor.ObservedAction) :
    ((RiskState.active state).step action).resource = observedRisk (CappedEncodingMonitor.State.applyObserved state action) := by
  cases hstep : CappedEncodingMonitor.State.applyObserved state action with
  | none => simp [RiskState.step, hstep, RiskState.resource, observedRisk]
  | some pair =>
      rcases pair with ⟨next, wasHit⟩
      cases wasHit <;> simp [RiskState.step, hstep, RiskState.resource, observedRisk]

theorem RiskState.expected_step_query_le (state : RiskState) (leafIndex : LeafIndex) :
    (∑' output, Pr{let x ← $ᵗ Digest}[x = output] * (state.step (.query leafIndex output)).resource) ≤
      state.resource + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
  cases state with
  | active state =>
      simp_rw [RiskState.resource_step_active]
      exact expected_observedRisk_query_le state leafIndex
  | disabled => simp only [RiskState.step, RiskState.resource, mul_zero, tsum_zero, zero_le]
  | hit =>
      simp only [RiskState.step, RiskState.resource, mul_one]
      exact le_add_right (OracleComp.tsum_prEvent_le_one _)

theorem RiskState.expected_step_sign_le (state : RiskState) (leafIndex : LeafIndex) :
    (∑' output, Pr{let x ← $ᵗ Digest}[x = output] * (state.step (.sign leafIndex output)).resource) ≤
      state.resource := by
  cases state with
  | active state =>
      simp_rw [RiskState.resource_step_active]
      exact expected_observedRisk_sign_le state leafIndex
  | disabled => simp only [RiskState.step, RiskState.resource, mul_zero, tsum_zero, le_refl]
  | hit => simpa only [RiskState.step, RiskState.resource, mul_one] using
      OracleComp.tsum_prEvent_le_one ($ᵗ Digest)

@[simp] theorem RiskState.run_disabled (actions : EncodingActionTrace) :
    RiskState.run .disabled actions = .disabled := by
  induction actions with
  | nil => rfl
  | cons action actions ih => exact ih

@[simp] theorem RiskState.run_hit (actions : EncodingActionTrace) :
    RiskState.run .hit actions = .hit := by
  induction actions with
  | nil => rfl
  | cons action actions ih => exact ih

theorem RiskState.run_active_hit_iff (state : EncodingMonitor.State) (actions : EncodingActionTrace) :
    RiskState.run (.active state) actions = .hit ↔ CappedEncodingMonitor.runObserved state actions = true := by
  induction actions generalizing state with
  | nil => simp [RiskState.run, CappedEncodingMonitor.runObserved]
  | cons action actions ih =>
      change RiskState.run ((RiskState.active state).step action) actions = .hit ↔ _
      rw [CappedEncodingMonitor.runObserved]
      cases hstep : CappedEncodingMonitor.State.applyObserved state action with
      | none => simp [RiskState.step, hstep]
      | some pair =>
          cases hhit : pair.2 <;> simp [RiskState.step, hstep, hhit, ih]

end Xmss.TargetSum.CappedEncodingMonitor

namespace Xmss.TargetSum.FirstLaneOracleSimulation

variable [Code]

open CappedEncodingMonitor

variable {Index : Type} [Fintype Index] [DecidableEq Index]

def IsEncodingQuery : (FirstLaneOracleSimulation.World Index).Domain → Prop
  | .encodingQuery _ => True
  | _ => False

noncomputable instance : DecidablePred (IsEncodingQuery (Index := Index)) := Classical.decPred _

noncomputable def encodingRiskStep (state : RiskState) (input : (FirstLaneOracleSimulation.World Index).Domain)
    (output : (FirstLaneOracleSimulation.World Index).Range input) : RiskState :=
  match input with
  | .encodingQuery leafIndex => state.step (.query leafIndex output)
  | .encodingSignAttempt leafIndex => state.step (.sign leafIndex output)
  | _ => state

noncomputable def encodingRiskImpl (table : Index → Digest) :
    QueryImpl (FirstLaneOracleSimulation.World Index) (StateT RiskState ProbComp) := ⟨fun input state =>
  (fun output => (output, encodingRiskStep state input output)) <$> FirstLaneOracleSimulation.eagerImpl table input⟩

noncomputable def eagerUnitImpl (table : Index → Digest) :
    QueryImpl (FirstLaneOracleSimulation.World Index) (StateT Unit ProbComp) := ⟨fun input _ =>
  (fun output => (output, ())) <$> FirstLaneOracleSimulation.eagerImpl table input⟩

omit [Fintype Index] [DecidableEq Index] in
theorem encodingRiskImpl_expected_step (table : Index → Digest)
    (input : (FirstLaneOracleSimulation.World Index).Domain) (state : RiskState) :
    (∑' result, Pr{let x ← (encodingRiskImpl table input).run state}[x = result] * result.2.resource) ≤
      state.resource + if IsEncodingQuery input then ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  change (∑' result, Pr{let x ← (fun output => (output, encodingRiskStep state input output)) <$> FirstLaneOracleSimulation.eagerImpl table input}[x = result] *
      result.2.resource) ≤ _
  rw [OracleComp.tsum_prEvent_map_mul]
  cases input with
  | encodingQuery leafIndex =>
      simpa only [encodingRiskStep, FirstLaneOracleSimulation.eagerImpl, uniformHashOutput, IsEncodingQuery, ↓reduceIte] using
        RiskState.expected_step_query_le state leafIndex
  | encodingSignAttempt leafIndex =>
      simpa only [encodingRiskStep, FirstLaneOracleSimulation.eagerImpl, uniformHashOutput, IsEncodingQuery, ↓reduceIte, add_zero]
        using RiskState.expected_step_sign_le state leafIndex
  | uniform n =>
      simp only [encodingRiskStep, IsEncodingQuery, ↓reduceIte, add_zero]
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl).trans_eq (one_mul _)
  | probe index target => simp [encodingRiskStep, FirstLaneOracleSimulation.eagerImpl, IsEncodingQuery]
  | reveal index => simp [encodingRiskStep, FirstLaneOracleSimulation.eagerImpl, IsEncodingQuery]

omit [Fintype Index] [DecidableEq Index] in
theorem expected_encodingRiskImpl_eq_eager (table : Index → Digest)
    (predicate : (FirstLaneOracleSimulation.World Index).Domain → Prop) [DecidablePred predicate]
    (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) (state : RiskState) :
    expectedSimulatedQueryCount (encodingRiskImpl table) predicate computation state =
      expectedSimulatedQueryCount (eagerUnitImpl table) predicate computation () := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind input next ih =>
      rw [expectedSimulatedQueryCount_query_bind, expectedSimulatedQueryCount_query_bind]
      congr 1
      change (∑' result, Pr{let x ← (fun output => (output, encodingRiskStep state input output)) <$> FirstLaneOracleSimulation.eagerImpl table input}[x = result] * _) =
        ∑' result, Pr{let x ← (fun output => (output, ())) <$> FirstLaneOracleSimulation.eagerImpl table input}[x = result] * _
      rw [OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
      simp_rw [ih]

omit [Fintype Index] [DecidableEq Index] in
theorem encodingRisk_hit_probability_le_expected (table : Index → Digest)
    (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    Pr{let result ← (simulateQ (encodingRiskImpl table) computation).run (.active EncodingMonitor.State.empty)}[result.2 = RiskState.hit] ≤
      ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
        expectedSimulatedQueryCount (eagerUnitImpl table) IsEncodingQuery computation () := by
  classical
  have hresource := expectedResource_le_initial_add_rate_mul_expectedQueryCount
    (encodingRiskImpl table) IsEncodingQuery RiskState.resource
    ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ (encodingRiskImpl_expected_step table)
    computation (.active EncodingMonitor.State.empty)
  simp only [RiskState.resource, CappedEncodingMonitor.State.pendingRisk_empty, zero_add,
    expected_encodingRiskImpl_eq_eager] at hresource
  apply le_trans _ hresource
  rw [OracleComp.prEvent_eq_tsum_ite]
  apply tsum_le_tsum
  intro result
  beta_reduce
  cases result.2 <;> simp

omit [Fintype Index] [DecidableEq Index] in
theorem encodingRisk_run_eq_trace (table : Index → Digest)
    (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) (state : RiskState) :
    (simulateQ (encodingRiskImpl table) computation).run state =
      (fun result => (result.1, RiskState.run state result.2.encodingActions)) <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) computation).run := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value => simp [simulateQ_pure, RiskState.run, FirstLaneOracleSimulation.ActionTrace.encodingActions]
  | query_bind input next ih =>
      rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, FirstLaneOracleSimulation.eagerTrace_query_bind_run]
      change ((fun output => (output, encodingRiskStep state input output)) <$> FirstLaneOracleSimulation.eagerImpl table input >>=
          fun result => (simulateQ (encodingRiskImpl table) (next result.1)).run result.2) = _
      simp only [bind_map_left, map_bind, map_pure, ih]
      refine bind_congr fun output => ?_
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun result => ?_
      simp only [Function.comp_apply]
      congr 2
      cases input <;> simp [RiskState.run, FirstLaneOracleSimulation.ActionTrace.encodingActions, FirstLaneOracleSimulation.traceFragment, encodingRiskStep]

omit [Fintype Index] [DecidableEq Index] in
/-- Encoding collisions in the existing first-lane trace are paid by actual expected
encoding queries. Signer attempts carry no additional first-lane collision charge. -/
theorem encodingFirstLane_probability_le_expected (table : Index → Digest)
    (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    Pr{let result ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) computation).run}[CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
        result.2.encodingActions = true] ≤
      ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
        expectedSimulatedQueryCount (eagerUnitImpl table) IsEncodingQuery computation () := by
  have h := encodingRisk_hit_probability_le_expected table computation
  rw [encodingRisk_run_eq_trace, prEvent_map] at h
  change Pr{let result ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) computation).run}[RiskState.run (.active EncodingMonitor.State.empty)
    result.2.encodingActions = .hit] ≤ _ at h
  simpa only [RiskState.run_active_hit_iff] using h

noncomputable def expectedEagerQueryCount (predicate : (FirstLaneOracleSimulation.World Index).Domain → Prop)
    [DecidablePred predicate] (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) : ℝ≥0∞ :=
  ∑' table, Pr{let x ← RevealProbeOracleSimulation.eagerTableSample}[x = table] *
    expectedSimulatedQueryCount (eagerUnitImpl table) predicate computation ()

theorem encodingFirstLane_eager_probability_le_expected
    (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    Pr{let result ← FirstLaneOracleSimulation.eagerExperiment computation}[CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
        result.2.2.encodingActions = true] ≤
      ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * expectedEagerQueryCount IsEncodingQuery computation := by
  simp only [FirstLaneOracleSimulation.eagerExperiment, bind_pure_comp, OracleComp.prEvent_bind_eq_tsum, prEvent_map]
  calc
    _ ≤ ∑' table, Pr{let x ← RevealProbeOracleSimulation.eagerTableSample}[x = table] *
        (((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
          expectedSimulatedQueryCount (eagerUnitImpl table) IsEncodingQuery computation ()) := by
      apply tsum_le_tsum
      intro table
      beta_reduce
      exact mul_le_mul' le_rfl (encodingFirstLane_probability_le_expected table computation)
    _ = _ := by
      simp_rw [mul_left_comm _ (((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹)]
      rw [ENNReal.tsum_mul_left]
      rfl

/-- info: 'Xmss.TargetSum.FirstLaneOracleSimulation.encodingFirstLane_probability_le_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodingFirstLane_probability_le_expected

/-- info: 'Xmss.TargetSum.FirstLaneOracleSimulation.encodingFirstLane_eager_probability_le_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodingFirstLane_eager_probability_le_expected

end Xmss.TargetSum.FirstLaneOracleSimulation
