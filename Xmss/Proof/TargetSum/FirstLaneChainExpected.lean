import Xmss.Proof.TargetSum.FirstLaneEncodingExpected
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Expected probe accounting for hidden chain values, including probes before a reveal. -/

open OracleComp OracleSpec ENNReal

set_option maxRecDepth 1000

open Xmss.Generic

namespace Xmss.TargetSum.FirstLaneOracleSimulation

variable [Code]

variable {Index : Type} [Fintype Index] [DecidableEq Index]

noncomputable local instance : SampleableType (Index → Digest) :=
  SampleableType.ofFintype (Index → Digest)

def IsProbeQuery : (FirstLaneOracleSimulation.World Index).Domain → Prop
  | .probe _ _ => True
  | _ => False

noncomputable instance : DecidablePred (IsProbeQuery (Index := Index)) := Classical.decPred _

noncomputable def expectedDeferredProbeQueries (state : AdaptiveRevealMonitor.State Index)
    (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) : ℝ≥0∞ :=
  ∑' base, Pr{let x ← RevealProbeOracleSimulation.eagerTableSample}[x = base] *
    expectedSimulatedQueryCount
      (eagerUnitImpl (RevealProbeOracleSimulation.extendTable state base))
      IsProbeQuery computation ()

omit [Code] in
theorem expected_uniformTable_update (index : Index) (weight : (Index → Digest) → ℝ≥0∞) :
    (∑' base, Pr{let x ← RevealProbeOracleSimulation.eagerTableSample}[x = base] * weight base) =
      ∑' value, Pr{let x ← $ᵗ Digest}[x = value] *
        ∑' base, Pr{let x ← RevealProbeOracleSimulation.eagerTableSample}[x = base] *
          weight (Function.update base index value) := by
  have hdist : (do
      let value ← $ᵗ Digest
      let base ← RevealProbeOracleSimulation.eagerTableSample
      pure (Function.update base index value) : ProbComp (Index → Digest)) =ᵈ
        RevealProbeOracleSimulation.eagerTableSample := by
    unfold RevealProbeOracleSimulation.eagerTableSample
    simpa only [bind_pure] using
      (RevealProbeOracleSimulation.evalDistEq_uniformTable_eq_bind_update index
        (pure : (Index → Digest) → ProbComp (Index → Digest))).symm
  calc
    _ = ∑' base, Pr{let x ← (do
          let value ← $ᵗ Digest
          let base ← RevealProbeOracleSimulation.eagerTableSample
          pure (Function.update base index value))}[x = base] * weight base := by
      apply tsum_congr
      intro base
      congr 1
      exact (hdist.prEvent_eq (· = base)).symm
    _ = _ := by
      simp only [OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_pure_mul]

omit [Fintype Index] [DecidableEq Index] in
omit [Code] in
theorem expected_eagerUnit_query_bind (table : Index → Digest)
    (predicate : (FirstLaneOracleSimulation.World Index).Domain → Prop) [DecidablePred predicate]
    (input : (FirstLaneOracleSimulation.World Index).Domain) (next : (FirstLaneOracleSimulation.World Index).Range input → OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedSimulatedQueryCount (eagerUnitImpl table) predicate
      (liftM ((FirstLaneOracleSimulation.World Index).query input) >>= next) () =
      (if predicate input then 1 else 0) +
        ∑' output, Pr{let x ← FirstLaneOracleSimulation.eagerImpl table input}[x = output] *
          expectedSimulatedQueryCount (eagerUnitImpl table) predicate (next output) () := by
  rw [expectedSimulatedQueryCount_query_bind]
  congr 1
  exact OracleComp.tsum_prEvent_map_mul _ _ _

omit [Code] in
theorem expectedDeferredProbeQueries_query_bind (state : AdaptiveRevealMonitor.State Index)
    (input : (FirstLaneOracleSimulation.World Index).Domain) (next : (FirstLaneOracleSimulation.World Index).Range input → OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedDeferredProbeQueries state (liftM ((FirstLaneOracleSimulation.World Index).query input) >>= next) =
      (if IsProbeQuery input then 1 else 0) +
        ∑' base, Pr{let x ← RevealProbeOracleSimulation.eagerTableSample}[x = base] *
          ∑' output, Pr{let x ← FirstLaneOracleSimulation.eagerImpl (RevealProbeOracleSimulation.extendTable state base) input}[x = output] *
            expectedSimulatedQueryCount
              (eagerUnitImpl (RevealProbeOracleSimulation.extendTable state base))
              IsProbeQuery (next output) () := by
  unfold expectedDeferredProbeQueries
  simp_rw [expected_eagerUnit_query_bind, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

omit [Code] in
theorem expectedDeferredProbeQueries_independent (state : AdaptiveRevealMonitor.State Index)
    (input : (FirstLaneOracleSimulation.World Index).Domain) (next : (FirstLaneOracleSimulation.World Index).Range input → OracleComp (FirstLaneOracleSimulation.World Index) α)
    (answers : ProbComp ((FirstLaneOracleSimulation.World Index).Range input))
    (hanswers : ∀ table : Index → Digest, FirstLaneOracleSimulation.eagerImpl table input = answers)
    (hprobe : ¬ IsProbeQuery input) :
    expectedDeferredProbeQueries state (liftM ((FirstLaneOracleSimulation.World Index).query input) >>= next) =
      ∑' output, Pr{let x ← answers}[x = output] * expectedDeferredProbeQueries state (next output) := by
  rw [expectedDeferredProbeQueries_query_bind]
  simp only [hprobe, if_false, zero_add, hanswers, expectedDeferredProbeQueries]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro output
  apply tsum_congr
  intro base
  exact mul_left_comm _ _ _

omit [Code] in
theorem expectedDeferredProbeQueries_probe (state : AdaptiveRevealMonitor.State Index)
    (index : Index) (target : Digest) (next : Unit → OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedDeferredProbeQueries state
        (liftM ((FirstLaneOracleSimulation.World Index).query (.probe index target)) >>= next) =
      1 + expectedDeferredProbeQueries state (next ()) := by
  rw [expectedDeferredProbeQueries_query_bind]
  simp [IsProbeQuery, FirstLaneOracleSimulation.eagerImpl, expectedDeferredProbeQueries]

omit [Code] in
theorem expectedDeferredProbeQueries_addPending (state : AdaptiveRevealMonitor.State Index)
    (index : Index) (target : Digest) (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedDeferredProbeQueries (state.addPending index target) computation =
      expectedDeferredProbeQueries state computation := rfl

omit [Code] in
theorem expectedDeferredProbeQueries_reveal_known (state : AdaptiveRevealMonitor.State Index)
    (index : Index) (value : Digest) (hknown : state.revealed index = some value)
    (next : Digest → OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedDeferredProbeQueries state (liftM ((FirstLaneOracleSimulation.World Index).query (.reveal index)) >>= next) =
      expectedDeferredProbeQueries state (next value) := by
  rw [expectedDeferredProbeQueries_query_bind]
  simp only [IsProbeQuery, ↓reduceIte, zero_add, FirstLaneOracleSimulation.eagerImpl,
    OracleComp.tsum_prEvent_pure_mul, RevealProbeOracleSimulation.extendTable, hknown, Option.getD_some]
  rfl

omit [Code] in
theorem expectedDeferredProbeQueries_reveal_fresh (state : AdaptiveRevealMonitor.State Index)
    (index : Index) (hhidden : state.revealed index = none)
    (next : Digest → OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedDeferredProbeQueries state (liftM ((FirstLaneOracleSimulation.World Index).query (.reveal index)) >>= next) =
      ∑' value, Pr{let x ← $ᵗ Digest}[x = value] *
        expectedDeferredProbeQueries (state.install index value) (next value) := by
  rw [expectedDeferredProbeQueries_query_bind]
  simp only [IsProbeQuery, ↓reduceIte, zero_add, FirstLaneOracleSimulation.eagerImpl,
    OracleComp.tsum_prEvent_pure_mul]
  rw [expected_uniformTable_update index]
  apply tsum_congr
  intro value
  congr 1
  apply tsum_congr
  intro base
  rw [RevealProbeOracleSimulation.extendTable_update_eq_install state index value base hhidden]
  simp only [RevealProbeOracleSimulation.extendTable, AdaptiveRevealMonitor.State.install,
    Function.update_self, Option.getD_some]

noncomputable def chainPendingRisk (state : AdaptiveRevealMonitor.State Index) : ℝ≥0∞ :=
  (state.pendingCount : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹

omit [Code] in
theorem chainPendingRisk_addPending_le (state : AdaptiveRevealMonitor.State Index)
    (index : Index) (target : Digest) :
    chainPendingRisk (state.addPending index target) ≤
      chainPendingRisk state + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold chainPendingRisk
  calc
    _ ≤ ((state.pendingCount + 1 : ℕ) : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
      gcongr
      exact state.pendingCount_addPending_le index target
    _ = _ := by simp [add_mul]

omit [Code] in
theorem chainPendingRisk_install_add (state : AdaptiveRevealMonitor.State Index)
    (index : Index) (value : Digest) :
    ((state.pending index).card : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ +
      chainPendingRisk (state.install index value) = chainPendingRisk state := by
  unfold chainPendingRisk
  rw [← add_mul, ← Nat.cast_add, Nat.add_comm, state.pendingCount_install_add]

omit [Fintype Index] [DecidableEq Index] in
omit [Code] in
theorem expected_affine (computation : ProbComp α) (constant rate : ℝ≥0∞)
    (weight : α → ℝ≥0∞) :
    (∑' value, Pr{let x ← computation}[x = value] * (constant + rate * weight value)) =
      constant + rate * ∑' value, Pr{let x ← computation}[x = value] * weight value := by
  simp_rw [mul_add, mul_left_comm _ rate]
  rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, OracleComp.tsum_prEvent_eq_one,
    one_mul]

omit [Fintype Index] [DecidableEq Index] in
omit [Code] in
theorem probEvent_bind_le_affine (computation : ProbComp α) (next : α → ProbComp Bool)
    (constant rate : ℝ≥0∞) (weight : α → ℝ≥0∞)
    (hnext : ∀ value, Pr{let x ← next value}[x = true] ≤ constant + rate * weight value) :
    Pr{let x ← computation >>= next}[x = true] ≤
      constant + rate * ∑' value, Pr{let x ← computation}[x = value] * weight value := by
  rw [OracleComp.prEvent_bind_eq_tsum, ← expected_affine]
  exact ENNReal.tsum_le_tsum fun value => mul_le_mul' le_rfl (hnext value)

omit [Code] in
theorem applyRevealRequest_true_probability_le_expected
    (state : AdaptiveRevealMonitor.State Index) (index : Index)
    (resume : Digest → AdaptiveRevealMonitor.State Index → ProbComp Bool)
    (cost : Digest → ℝ≥0∞)
    (hresume : ∀ value,
      Pr{let x ← resume value (state.install index value)}[x = true] ≤
        chainPendingRisk (state.install index value) +
          ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * cost value) :
    Pr{let x ← FirstLaneOracleSimulation.applyRevealRequest state index resume}[x = true] ≤
      chainPendingRisk state + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
        ∑' value, Pr{let x ← $ᵗ Digest}[x = value] * cost value := by
  classical
  let remaining := chainPendingRisk (state.install index 0)
  have hremaining (value : Digest) : chainPendingRisk (state.install index value) = remaining := rfl
  have hpointwise (value : Digest) :
      Pr{let x ← (if value ∈ state.pending index then pure true
        else resume value (state.install index value))}[x = true] ≤
      (if value ∈ state.pending index then 1 else 0) +
        (remaining + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * cost value) := by
    by_cases hhit : value ∈ state.pending index
    · simp only [hhit, if_true, prEvent_pure]
      exact le_add_right le_rfl
    · simpa only [hhit, if_false, zero_add, hremaining] using hresume value
  unfold FirstLaneOracleSimulation.applyRevealRequest
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' value, Pr{let x ← $ᵗ Digest}[x = value] *
        ((if value ∈ state.pending index then 1 else 0) +
          (remaining + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * cost value)) :=
      ENNReal.tsum_le_tsum fun value => mul_le_mul' le_rfl (hpointwise value)
    _ = Pr{let value ← $ᵗ Digest}[value ∈ state.pending index] +
        (remaining + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
          ∑' value, Pr{let x ← $ᵗ Digest}[x = value] * cost value) := by
      simp_rw [mul_add]
      rw [ENNReal.tsum_add]
      congr 1
      · rw [OracleComp.prEvent_eq_tsum_ite]
        apply tsum_congr
        intro value
        split_ifs <;> simp only [mul_one, mul_zero]
      · simpa only [mul_add] using expected_affine ($ᵗ Digest) remaining
          ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ cost
    _ ≤ ((state.pending index).card : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ +
        (remaining + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
          ∑' value, Pr{let x ← $ᵗ Digest}[x = value] * cost value) :=
      add_le_add (RevealProbeOracleSimulation.uniformDigest_mem_finset_le _) le_rfl
    _ = _ := by rw [← add_assoc, chainPendingRisk_install_add]

theorem structuralExperiment_chain_probability_le_expected
    (state : AdaptiveRevealMonitor.State Index)
    (hvalid : RevealProbeOracleSimulation.StateValid state)
    (fuel : Nat) (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    Pr{let x ← FirstLaneOracleSimulation.structuralExperiment none state fuel computation}[x = true] ≤
      chainPendingRisk state + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
        expectedDeferredProbeQueries state computation := by
  induction computation using OracleComp.inductionOn generalizing state fuel with
  | pure value =>
      simpa [FirstLaneOracleSimulation.structuralExperiment, FirstLaneOracleSimulation.runStructural, chainPendingRisk,
        expectedDeferredProbeQueries, RevealProbeOracleSimulation.eagerTableSample] using
        RevealProbeOracleSimulation.eagerFinalize_true_probability_le state hvalid
  | query_bind input next ih =>
      have hindependent (answers : ProbComp ((FirstLaneOracleSimulation.World Index).Range input)) (nextFuel : Nat)
          (hdist : FirstLaneOracleSimulation.structuralExperiment none state fuel
              (liftM ((FirstLaneOracleSimulation.World Index).query input) >>= next) =ᵈ
            (answers >>= fun output => FirstLaneOracleSimulation.structuralExperiment none state nextFuel (next output)))
          (hcount : expectedDeferredProbeQueries state (liftM ((FirstLaneOracleSimulation.World Index).query input) >>= next) =
            ∑' output, Pr{let x ← answers}[x = output] * expectedDeferredProbeQueries state (next output)) :
          Pr{let x ← (FirstLaneOracleSimulation.structuralExperiment none state fuel
            (liftM ((FirstLaneOracleSimulation.World Index).query input) >>= next))}[x = true] ≤
            chainPendingRisk state + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
              expectedDeferredProbeQueries state (liftM ((FirstLaneOracleSimulation.World Index).query input) >>= next) := by
        rw [hcount]
        refine (hdist.prEvent_eq (· = true)).le.trans ?_
        exact probEvent_bind_le_affine answers
          (fun output => FirstLaneOracleSimulation.structuralExperiment none state nextFuel (next output))
          _ _ _ (fun output => ih output state hvalid nextFuel)
      cases input with
      | uniform n =>
          apply hindependent (liftM (unifSpec.query n)) fuel
          · rw [FirstLaneOracleSimulation.structuralExperiment_query_bind]
            simp only [FirstLaneOracleSimulation.runEagerQuery]
            exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
          · exact expectedDeferredProbeQueries_independent state _ next _ (fun _ => rfl)
              (by simp [IsProbeQuery])
      | encodingQuery leafIndex =>
          cases fuel with
          | zero =>
              rw [FirstLaneOracleSimulation.structuralExperiment_query_bind]
              simp only [FirstLaneOracleSimulation.runEagerQuery, bind_pure_comp]
              exact le_add_right
                (RevealProbeOracleSimulation.eagerFinalize_true_probability_le state hvalid)
          | succ remaining =>
              apply hindependent uniformHashOutput remaining
              · rw [FirstLaneOracleSimulation.structuralExperiment_query_bind]
                simp only [FirstLaneOracleSimulation.runEagerQuery, FirstLaneOracleSimulation.applyEncodingRequest]
                exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
              · exact expectedDeferredProbeQueries_independent state _ next _ (fun _ => rfl)
                  (by simp [IsProbeQuery])
      | encodingSignAttempt leafIndex =>
          apply hindependent uniformHashOutput fuel
          · rw [FirstLaneOracleSimulation.structuralExperiment_query_bind]
            simp only [FirstLaneOracleSimulation.runEagerQuery, FirstLaneOracleSimulation.applyEncodingRequest]
            exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
          · exact expectedDeferredProbeQueries_independent state _ next _ (fun _ => rfl)
              (by simp [IsProbeQuery])
      | probe index target =>
          cases fuel with
          | zero =>
              rw [FirstLaneOracleSimulation.structuralExperiment_query_bind]
              simp only [FirstLaneOracleSimulation.runEagerQuery, bind_pure_comp]
              exact le_add_right
                (RevealProbeOracleSimulation.eagerFinalize_true_probability_le state hvalid)
          | succ remaining =>
              rw [FirstLaneOracleSimulation.structuralExperiment_query_bind, expectedDeferredProbeQueries_probe]
              cases hrevealed : state.revealed index with
              | some value =>
                  simp only [FirstLaneOracleSimulation.runEagerQuery, hrevealed]
                  change Pr{let x ← FirstLaneOracleSimulation.structuralExperiment none state remaining (next ())}[x = true] ≤ _
                  refine (ih () state hvalid remaining).trans ?_
                  gcongr
                  exact le_add_left le_rfl
              | none =>
                  simp only [FirstLaneOracleSimulation.runEagerQuery, hrevealed]
                  change Pr{let x ← (FirstLaneOracleSimulation.structuralExperiment none
                    (state.addPending index target) remaining (next ()))}[x = true] ≤ _
                  refine (ih () (state.addPending index target)
                    (hvalid.addPending index target hrevealed) remaining).trans ?_
                  rw [expectedDeferredProbeQueries_addPending]
                  calc
                    _ ≤ (chainPendingRisk state + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) +
                        ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
                          expectedDeferredProbeQueries state (next ()) :=
                      add_le_add (chainPendingRisk_addPending_le state index target) le_rfl
                    _ = _ := by rw [mul_add, mul_one, add_assoc]
      | reveal index =>
          cases hrevealed : state.revealed index with
          | some value =>
              rw [FirstLaneOracleSimulation.structuralExperiment_query_bind,
                expectedDeferredProbeQueries_reveal_known state index value hrevealed]
              simp only [FirstLaneOracleSimulation.runEagerQuery, hrevealed, RevealProbeOracleSimulation.extendTable,
                Option.getD_some]
              exact ih value state hvalid fuel
          | none =>
              let resume := fun value nextState =>
                FirstLaneOracleSimulation.structuralExperiment none nextState fuel (next value)
              have hdist : FirstLaneOracleSimulation.structuralExperiment none state fuel
                    (liftM ((FirstLaneOracleSimulation.World Index).query (.reveal index)) >>= next) =ᵈ
                  FirstLaneOracleSimulation.applyRevealRequest state index resume := by
                rw [FirstLaneOracleSimulation.structuralExperiment_query_bind]
                simp only [FirstLaneOracleSimulation.runEagerQuery, hrevealed]
                simpa [resume, FirstLaneOracleSimulation.structuralExperiment] using
                  FirstLaneOracleSimulation.evalDistEq_eagerTableSample_applyRevealRequest state index hrevealed
                    fun table value nextState => FirstLaneOracleSimulation.runStructural table none nextState fuel (next value)
              rw [expectedDeferredProbeQueries_reveal_fresh state index hrevealed]
              refine (hdist.prEvent_eq (· = true)).le.trans ?_
              exact applyRevealRequest_true_probability_le_expected state index resume
                (fun value => expectedDeferredProbeQueries (state.install index value) (next value))
                (fun value => ih value (state.install index value) (hvalid.install index value) fuel)

theorem chainFirstLane_probability_eq_structuralExperiment
    (fuel : Nat) (computation : OracleComp (FirstLaneOracleSimulation.World Index) α)
    (hbound : computation.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery fuel) :
    Pr{let result ← FirstLaneOracleSimulation.eagerExperiment computation}[RevealProbeOracleSimulation.runObserved result.1
        AdaptiveRevealMonitor.State.empty result.2.2.chainActions = true] =
    Pr{let x ← FirstLaneOracleSimulation.structuralExperiment none AdaptiveRevealMonitor.State.empty fuel computation}[x = true] := by
  unfold FirstLaneOracleSimulation.eagerExperiment FirstLaneOracleSimulation.structuralExperiment
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
  apply tsum_congr
  intro table
  congr 1
  rw [bind_pure_comp, prEvent_map]
  change Pr{let result ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) computation).run}[RevealProbeOracleSimulation.runObserved table
      AdaptiveRevealMonitor.State.empty result.2.chainActions = true] =
      Pr{let x ← FirstLaneOracleSimulation.runStructural table none AdaptiveRevealMonitor.State.empty fuel computation}[x = true]
  calc
    _ = Pr{let x ← ((fun result => FirstLaneOracleSimulation.runObserved table none
        AdaptiveRevealMonitor.State.empty result.2) <$>
          (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) computation).run)}[x = true] := by
      rw [prEvent_map]
      refine prEvent_congr _ _ _ fun result => ?_
      simp [FirstLaneOracleSimulation.runObserved_eq_projected]
    _ = _ := (FirstLaneOracleSimulation.evalDistEq_runObserved_eagerTrace_runStructural table none
      AdaptiveRevealMonitor.State.empty fuel computation hbound).prEvent_eq (· = true)

/-- A probe costs at most one inverse digest-space factor even if the adversary probes
before the value is revealed and chooses its later queries adaptively. -/
theorem chainFirstLane_eager_probability_le_expected
    (fuel : Nat) (computation : OracleComp (FirstLaneOracleSimulation.World Index) α)
    (hbound : computation.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery fuel) :
    Pr{let result ← FirstLaneOracleSimulation.eagerExperiment computation}[RevealProbeOracleSimulation.runObserved result.1
        AdaptiveRevealMonitor.State.empty result.2.2.chainActions = true] ≤
      ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * expectedEagerQueryCount IsProbeQuery computation := by
  rw [chainFirstLane_probability_eq_structuralExperiment fuel computation hbound]
  have h := structuralExperiment_chain_probability_le_expected AdaptiveRevealMonitor.State.empty
    RevealProbeOracleSimulation.stateValid_empty fuel computation
  simp only [chainPendingRisk, AdaptiveRevealMonitor.State.pendingCount_empty,
    Nat.cast_zero, zero_mul, zero_add] at h
  exact h

omit [Code] in
theorem expectedEagerQueryCount_hazards (computation : OracleComp (FirstLaneOracleSimulation.World Index) α) :
    expectedEagerQueryCount FirstLaneOracleSimulation.IsHazardQuery computation =
      expectedEagerQueryCount IsEncodingQuery computation + expectedEagerQueryCount IsProbeQuery computation := by
  unfold expectedEagerQueryCount
  rw [← tsum_add]
  apply tsum_congr
  intro table
  rw [← mul_add]
  congr 1
  have hor := expectedSimulatedQueryCount_or_of_disjoint (eagerUnitImpl table)
    IsEncodingQuery IsProbeQuery
    (fun input => by cases input <;> simp [IsEncodingQuery, IsProbeQuery]) computation ()
  rw [← hor]
  apply le_antisymm
  · apply expectedSimulatedQueryCount_mono
    intro input
    cases input <;> simp [FirstLaneOracleSimulation.IsHazardQuery, IsEncodingQuery, IsProbeQuery]
  · apply expectedSimulatedQueryCount_mono
    intro input
    cases input <;> simp [FirstLaneOracleSimulation.IsHazardQuery, IsEncodingQuery, IsProbeQuery]

/-- Both components of the existing first-lane event are charged to the expected number
of hazard queries, without charging the unused part of a worst-case query allowance. -/
theorem combinedHit_eager_probability_le_expected
    (fuel : Nat) (computation : OracleComp (FirstLaneOracleSimulation.World Index) α)
    (hbound : computation.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery fuel) :
    Pr{let result ← FirstLaneOracleSimulation.eagerExperiment computation}[FirstLaneOracleSimulation.CombinedHit result.1 result.2.2] ≤
      ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * expectedEagerQueryCount FirstLaneOracleSimulation.IsHazardQuery computation := by
  calc
    _ ≤ Pr{let result ← FirstLaneOracleSimulation.eagerExperiment computation}[CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
          result.2.2.encodingActions = true] +
        Pr{let result ← FirstLaneOracleSimulation.eagerExperiment computation}[RevealProbeOracleSimulation.runObserved result.1
          AdaptiveRevealMonitor.State.empty result.2.2.chainActions = true] :=
      prEvent_or_le _ _ _
    _ ≤ ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * expectedEagerQueryCount IsEncodingQuery computation +
        ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ * expectedEagerQueryCount IsProbeQuery computation :=
      add_le_add (encodingFirstLane_eager_probability_le_expected computation)
        (chainFirstLane_eager_probability_le_expected fuel computation hbound)
    _ = _ := by rw [expectedEagerQueryCount_hazards, mul_add]

/-- info: 'Xmss.TargetSum.FirstLaneOracleSimulation.chainFirstLane_eager_probability_le_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chainFirstLane_eager_probability_le_expected

/-- info: 'Xmss.TargetSum.FirstLaneOracleSimulation.combinedHit_eager_probability_le_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combinedHit_eager_probability_le_expected

end Xmss.TargetSum.FirstLaneOracleSimulation
