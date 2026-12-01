import Xmss.Proof.TargetSum.Deterministic.SignerCost
import Xmss.Proof.Generic.Deterministic.CostState
import Xmss.Proof.Generic.Deterministic.RequestSampling
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! Transfer the full adaptive adversary phase to table signing, retaining the original
cost of two hashes per signing attempt and one hash per direct query. -/

open OracleComp OracleSpec

open Xmss.Generic

namespace Xmss.TargetSum.Seeded

noncomputable def chargedSigning (weight : Nat)
    (computation : OracleComp OracleWorld (Option Generic.Signature)) :
    StateT Seeded.CostState ProbComp (Option Generic.Signature) := fun state =>
  (fun result => (result.1.1, result.2, state.2 + weight * result.1.2)) <$>
    (simulateQ romImpl (countHashQueries computation)).run state.1

theorem chargedSigning_cache_le (weight : Nat)
    (computation : OracleComp OracleWorld (Option Generic.Signature)) (state : Seeded.CostState)
    (result : Option Generic.Signature × Seeded.CostState)
    (hresult : result ∈ support ((chargedSigning weight computation).run state)) :
    state.1 ≤ result.2.1 := by
  change result ∈ support ((fun result =>
    (result.1.1, result.2, state.2 + weight * result.1.2)) <$>
      (simulateQ romImpl (countHashQueries computation)).run state.1) at hresult
  rw [support_map] at hresult
  obtain ⟨record, hrecord, rfl⟩ := hresult
  exact xmssRom_cache_le _ _ _ hrecord

noncomputable def tablePhaseCostImpl (randomizers : Seeded.RandomizerOutputs)
    (secretKey : Generic.SecretKey) :
    QueryImpl (OracleWorld + SigningSpec) (StateT Seeded.CostState ProbComp) :=
  Seeded.worldHandler Seeded.costHash + (⟨fun (request : SignRequest) =>
    chargedSigning 2 ((Seeded.tableScheme randomizers).sign secretKey request.epoch request.message)⟩ :
      QueryImpl SigningSpec (StateT Seeded.CostState ProbComp))

theorem tablePhaseCostImpl_cache_le (randomizers : Seeded.RandomizerOutputs)
    (secretKey : Generic.SecretKey) (input : (OracleWorld + SigningSpec).Domain)
    (state : Seeded.CostState) (result : (OracleWorld + SigningSpec).Range input × Seeded.CostState)
    (hresult : result ∈ support ((tablePhaseCostImpl randomizers secretKey input).run state)) :
    state.1 ≤ result.2.1 := by
  cases input with
  | inl input =>
      rw [tablePhaseCostImpl, QueryImpl.add_apply_inl, Seeded.run_costQuery, support_map] at hresult
      obtain ⟨record, hrecord, rfl⟩ := hresult
      exact romImpl_query_cache_le input state.1 record hrecord
  | inr request =>
      rw [tablePhaseCostImpl, QueryImpl.add_apply_inr] at hresult
      exact chargedSigning_cache_le 2 _ state result hresult

theorem evalDistEq_cost_sign_table
    (seed : MasterSeed) (secretKey : Generic.SecretKey)
    (randomizers : Seeded.RandomizerOutputs) (leafIndex : LeafIndex) (message : Message)
    (state : Seeded.CostState)
    (hcache : ∀ position, state.1 (Seeded.randomizerInputs secretKey.parameter seed position) =
      some (randomizers position)) :
    (simulateQ (Seeded.worldHandler Seeded.costHash)
      (Seeded.scheme.sign ⟨seed, secretKey⟩ leafIndex message)).run state =ᵈ
      (chargedSigning 2
        ((Seeded.tableScheme randomizers).sign secretKey leafIndex message)).run state := by
  rw [Seeded.run_costWorld]
  refine ((evalDistEq_counted_sign_twice_tableSign _ _ _ _ _ _ hcache).map _).trans ?_
  simp only [chargedSigning, StateT.run, Functor.map_map]
  exact EvalDistEq.rfl

theorem evalDistEq_cost_runSigning_table
    {α : Type} (seed : MasterSeed) (secretKey : Generic.SecretKey)
    (randomizers : Seeded.RandomizerOutputs)
    (computation : OracleComp (OracleWorld + SigningSpec) α) (state : Seeded.CostState)
    (hcache : ∀ position, state.1 (Seeded.randomizerInputs secretKey.parameter seed position) =
      some (randomizers position)) :
    (simulateQ (Seeded.worldHandler Seeded.costHash)
      (Seeded.runSigning (fun (request : SignRequest) => Generic.Seeded.sign ⟨seed, secretKey⟩ request.epoch request.message)
        computation)).run state =ᵈ
      (simulateQ (tablePhaseCostImpl randomizers secretKey) computation).run state := by
  rw [Seeded.simulateQ_runSigning]
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value => exact EvalDistEq.rfl
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hquery : (((Seeded.worldHandler Seeded.costHash) + (⟨fun (request : SignRequest) =>
          simulateQ (Seeded.worldHandler Seeded.costHash)
            (liftM (Generic.Seeded.sign ⟨seed, secretKey⟩ request.epoch request.message :
              OracleComp HashSpec (Option Generic.Signature)) : OracleComp OracleWorld _)⟩ :
                QueryImpl SigningSpec (StateT Seeded.CostState ProbComp))) input).run state =ᵈ
          (tablePhaseCostImpl randomizers secretKey input).run state := by
        cases input with
        | inl input => exact EvalDistEq.rfl
        | inr request => exact evalDistEq_cost_sign_table _ _ _ _ _ _ hcache
      refine (hquery.bind_left _).trans (EvalDistEq.bind_congr_of_support _ fun result hresult => ?_)
      exact ih result.1 result.2 (fun position =>
        tablePhaseCostImpl_cache_le randomizers secretKey input state result hresult (hcache position))

theorem tablePhaseCost_le_of_hashQueryBound
    {α : Type} (seed : MasterSeed) (secretKey : Generic.SecretKey)
    (randomizers : Seeded.RandomizerOutputs)
    (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec)
    (hcache : ∀ position, cache (Seeded.randomizerInputs secretKey.parameter seed position) =
      some (randomizers position)) (q : Nat)
    (hbound : HashQueryBound
      (Seeded.runSigning (fun (request : SignRequest) => Generic.Seeded.sign ⟨seed, secretKey⟩ request.epoch request.message)
        computation) cache q)
    (result : α × Seeded.CostState)
    (hresult : result ∈ support
      ((simulateQ (tablePhaseCostImpl randomizers secretKey) computation).run (cache, 0))) :
    result.2.2 ≤ q := by
  apply (Seeded.hashQueryBound_iff_costState _ cache q).1 hbound result
  rw [OracleComp.support_eq_of_evalDistEq
    (evalDistEq_cost_runSigning_table _ _ _ computation (cache, 0) hcache)]
  exact hresult

/-- info: 'Xmss.TargetSum.Seeded.evalDistEq_cost_runSigning_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalDistEq_cost_runSigning_table

/-- info: 'Xmss.TargetSum.Seeded.tablePhaseCost_le_of_hashQueryBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tablePhaseCost_le_of_hashQueryBound

end Xmss.TargetSum.Seeded
