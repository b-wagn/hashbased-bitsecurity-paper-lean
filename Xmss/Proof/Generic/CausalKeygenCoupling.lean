import Xmss.Proof.Generic.ChainOraclePresampling
import Xmss.Proof.Generic.EncodingOracleSimulation

open OracleComp OracleSpec ENNReal

namespace Xmss.Generic

variable [Code]

theorem simulate_chainHash_run_of_fresh
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) (cache : QueryCache HashSpec)
    (habsent : cache
      (CacheView.chainInput parameter leafIndex chain step value) = none) :
    (simulateQ randomOracle
      (Hashing.chainHash parameter leafIndex chain step value :
        OracleComp HashSpec Digest)).run cache =
      (fun output => (output,
        cache.cacheQuery
          (CacheView.chainInput parameter leafIndex chain step value)
          output)) <$> uniformHashOutput := by
  rw [Hashing.chainHash, Hashing.tweakableHash, Hashing.oracleHash, simulateQ_HasQuery_query]
  exact randomOracle_run_none_eq_uniformHashOutput _ _ habsent

noncomputable def programmedChainExtension
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (values : Vector Digest (n + 1))
    (cache : QueryCache HashSpec) :
    ProbComp (Vector Digest ((n + 1) + 1) × QueryCache HashSpec) := do
  let next ← $ᵗ Digest
  pure (values.push next,
    cache.cacheQuery
      (CacheView.chainInput parameter leafIndex chain step values.back)
      next)

set_option maxRecDepth 100000 in
theorem evalDistEq_chainExtension_programmed
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (values : Vector Digest (n + 1))
    (cache : QueryCache HashSpec)
    (habsent : cache
      (CacheView.chainInput parameter leafIndex chain step values.back) = none) :
    (simulateQ randomOracle ((do
      let next ← Hashing.chainHash parameter leafIndex chain step values.back
      pure (values.push next)) :
        OracleComp HashSpec (Vector Digest ((n + 1) + 1)))).run
        cache =ᵈ
    programmedChainExtension parameter leafIndex chain step values cache := by
  rw [simulateQ_bind, StateT.run_bind,
    simulate_chainHash_run_of_fresh parameter leafIndex chain step values.back
      cache habsent]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, simulateQ_pure, StateT.run_pure]
  exact EvalDistEq.rfl

noncomputable def programmedChainTrajectory
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position : Nat) : (steps : Nat) → Digest → QueryCache HashSpec →
      ProbComp (Vector Digest (steps + 1) × QueryCache HashSpec)
  | 0, value, cache => pure (Vector.ofFn (fun _ => value), cache)
  | steps + 1, value, cache => do
      let prior ← programmedChainTrajectory parameter leafIndex chain position
        steps value cache
      if hvalid : position + steps < chainLength - 1 then
        programmedChainExtension parameter leafIndex chain ⟨position + steps, hvalid⟩
          prior.1 prior.2
      else
        pure (prior.1.push 0, prior.2)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
theorem evalDistEq_chainTrajectory_programmed
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position : Nat) : ∀ (steps : Nat) (value : Digest)
      (cache : QueryCache HashSpec),
      position + steps ≤ chainLength - 1 →
      (∀ step : ChainStep, ∀ input,
        AtHashAddress parameter (.chain leafIndex chain step) input →
          cache input = none) →
      (simulateQ randomOracle
        (Wots.chainTrajectory parameter leafIndex chain position steps value)).run
          cache =ᵈ
      programmedChainTrajectory parameter leafIndex chain position steps
        value cache := by
  intro steps
  induction steps with
  | zero =>
      intro value cache _hsteps _habsent
      simp only [Wots.chainTrajectory_zero, programmedChainTrajectory, simulateQ_pure,
        StateT.run_pure]
      exact EvalDistEq.rfl
  | succ steps ih =>
      intro value cache hsteps habsent
      have hvalid : position + steps < chainLength - 1 := by
        omega
      rw [Wots.chainTrajectory_succ, programmedChainTrajectory]
      simp only [hvalid, ↓reduceDIte, simulateQ_bind, StateT.run_bind,
        simulateQ_pure, StateT.run_pure]
      let actualPrior := (simulateQ randomOracle
        (Wots.chainTrajectory parameter leafIndex chain position steps value)).run
          cache
      let programmedPrior := programmedChainTrajectory parameter leafIndex chain
        position steps value cache
      let actualExtension := fun prior :
          Vector Digest (steps + 1) × QueryCache HashSpec =>
        (simulateQ randomOracle
          (Hashing.chainHash parameter leafIndex chain
            ⟨position + steps, hvalid⟩ prior.1.back :
            OracleComp HashSpec Digest)).run prior.2 >>= fun hashed =>
          pure (prior.1.push hashed.1, hashed.2)
      let programmedExtension := fun prior :
          Vector Digest (steps + 1) × QueryCache HashSpec =>
        programmedChainExtension parameter leafIndex chain
          ⟨position + steps, hvalid⟩ prior.1 prior.2
      change actualPrior >>= actualExtension =ᵈ programmedPrior >>= programmedExtension
      have hprior : actualPrior =ᵈ programmedPrior := ih value cache (by omega) habsent
      refine (hprior.bind_left actualExtension).trans
        (EvalDistEq.bind_congr_of_support programmedPrior fun prior hprior' => ?_)
      have hpriorActual : prior ∈ support actualPrior := by
        rw [support_eq_of_evalDistEq hprior]
        exact hprior'
      have hfresh : prior.2
          (CacheView.chainInput parameter leafIndex chain
            ⟨position + steps, hvalid⟩ prior.1.back) = none := by
        apply CacheReplay.cache_none_of_zero_query_bound
          (Wots.chainTrajectory parameter leafIndex chain position steps value)
          (CacheView.chainInput parameter leafIndex chain
            ⟨position + steps, hvalid⟩ prior.1.back)
          cache prior.2 prior.1
        · apply OracleComp.IsQueryBoundP.of_imp
            (p' := AtHashAddress parameter
              (.chain leafIndex chain ⟨position + steps, hvalid⟩))
          · intro input heq
            subst input
            exact (atHashAddress_tweakableHashInput_iff
              parameter _ _ _).2 rfl
          · apply Wots.chainTrajectory_queryBound_zero_of_avoids
            intro offset hoffset hoffsetValid heq
            simp only [HashDomain.chain.injEq, Fin.mk.injEq] at heq
            omega
        · apply habsent ⟨position + steps, hvalid⟩
          exact (atHashAddress_tweakableHashInput_iff
            parameter _ _ _).2 rfl
        · exact hpriorActual
      simpa [actualExtension, programmedExtension, simulateQ_bind,
        StateT.run_bind, simulateQ_pure, StateT.run_pure] using
        (evalDistEq_chainExtension_programmed parameter leafIndex chain
          ⟨position + steps, hvalid⟩ prior.1 prior.2 hfresh)

noncomputable def programmedFixedSeedChainTrajectoriesFromCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    QueryCache HashSpec → List LeafIndex →
      ProbComp (List (Vector Digest (steps + 1)) × QueryCache HashSpec)
  | cache, [] => pure ([], cache)
  | cache, leafIndex :: leafIndices => do
      let first ← programmedChainTrajectory parameter leafIndex chain 0 steps
        (secret leafIndex chain) cache
      let rest ← programmedFixedSeedChainTrajectoriesFromCache parameter secret
        chain steps first.2 leafIndices
      pure (first.1 :: rest.1, rest.2)

theorem programmedFixedSeedChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (leafIndices : List LeafIndex) :
    programmedFixedSeedChainTrajectoriesFromCache parameter secret chain steps
      cache (leafIndex :: leafIndices) = (do
        let first ← programmedChainTrajectory parameter leafIndex chain 0 steps
          (secret leafIndex chain) cache
        let rest ← programmedFixedSeedChainTrajectoriesFromCache parameter secret
          chain steps first.2 leafIndices
        pure (first.1 :: rest.1, rest.2)) := rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
theorem evalDistEq_fixedSeedChainTrajectories_programmed
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    ∀ (leafIndices : List LeafIndex) (cache : QueryCache HashSpec),
      leafIndices.Nodup →
      (∀ leafIndex ∈ leafIndices, ∀ step : ChainStep, ∀ input,
        AtHashAddress parameter (.chain leafIndex chain step) input →
          cache input = none) →
      Wots.fixedSeedChainTrajectoriesFromCache parameter secret
        chain steps cache leafIndices =ᵈ
      programmedFixedSeedChainTrajectoriesFromCache parameter secret
        chain steps cache leafIndices := by
  intro leafIndices
  induction leafIndices with
  | nil =>
      intro cache _hnodup _habsent
      exact EvalDistEq.rfl
  | cons leafIndex leafIndices ih =>
      intro cache hnodup habsent
      have hnotMem : leafIndex ∉ leafIndices := (List.nodup_cons.mp hnodup).1
      have htailNodup : leafIndices.Nodup := (List.nodup_cons.mp hnodup).2
      rw [Wots.fixedSeedChainTrajectoriesFromCache_cons,
        programmedFixedSeedChainTrajectoriesFromCache_cons]
      let actualFirst := (simulateQ randomOracle
        (Wots.chainTrajectory parameter leafIndex chain 0 steps
          (secret leafIndex chain))).run cache
      let programmedFirst := programmedChainTrajectory parameter leafIndex chain 0
        steps (secret leafIndex chain) cache
      let actualRest := fun first :
          Vector Digest (steps + 1) × QueryCache HashSpec =>
        Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
          steps first.2 leafIndices >>= fun rest =>
        pure (first.1 :: rest.1, rest.2)
      let programmedRest := fun first :
          Vector Digest (steps + 1) × QueryCache HashSpec =>
        programmedFixedSeedChainTrajectoriesFromCache parameter secret chain
          steps first.2 leafIndices >>= fun rest =>
        pure (first.1 :: rest.1, rest.2)
      change actualFirst >>= actualRest =ᵈ programmedFirst >>= programmedRest
      have hfirst : actualFirst =ᵈ programmedFirst := by
        apply evalDistEq_chainTrajectory_programmed parameter leafIndex chain 0
          steps (secret leafIndex chain) cache
        · simpa using hsteps
        · intro step input haddress
          exact habsent leafIndex (by simp) step input haddress
      refine (hfirst.bind_left actualRest).trans
        (EvalDistEq.bind_congr_of_support programmedFirst fun first hfirstProgrammed => ?_)
      have hfirstActual : first ∈ support actualFirst := by
        rw [support_eq_of_evalDistEq hfirst]
        exact hfirstProgrammed
      have htailAbsent : ∀ later ∈ leafIndices, ∀ step : ChainStep, ∀ input,
          AtHashAddress parameter (.chain later chain step) input →
            first.2 input = none := by
        intro later hlater step input haddress
        apply CacheReplay.cache_none_of_zero_query_bound
          (Wots.chainTrajectory parameter leafIndex chain 0 steps
            (secret leafIndex chain)) input cache first.2 first.1
        · apply OracleComp.IsQueryBoundP.of_imp
            (p' := AtHashAddress parameter (.chain later chain step))
          · intro candidate heq
            subst candidate
            exact haddress
          · apply Wots.chainTrajectory_queryBound_zero_of_avoids
            intro offset hoffset hoffsetValid heq
            simp only [HashDomain.chain.injEq] at heq
            exact hnotMem (heq.1 ▸ hlater)
        · exact habsent later (by simp [hlater]) step input haddress
        · exact hfirstActual
      have hrest := ih first.2 htailNodup htailAbsent
      exact hrest.bind_left _

/-- The output-measure form of `evalDistEq_fixedSeedChainTrajectories_programmed`. -/
theorem evalDist_fixedSeedChainTrajectories_eq_programmed
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1)
    [MeasurableSpace (List (Vector Digest (steps + 1)) × QueryCache HashSpec)]
    (leafIndices : List LeafIndex) (cache : QueryCache HashSpec)
    (hnodup : leafIndices.Nodup)
    (habsent : ∀ leafIndex ∈ leafIndices, ∀ step : ChainStep, ∀ input,
      AtHashAddress parameter (.chain leafIndex chain step) input →
        cache input = none) :
    𝒟[Wots.fixedSeedChainTrajectoriesFromCache parameter secret
        chain steps cache leafIndices] =
      𝒟[programmedFixedSeedChainTrajectoriesFromCache parameter secret
        chain steps cache leafIndices] :=
  (evalDistEq_fixedSeedChainTrajectories_programmed parameter secret chain steps hsteps
    leafIndices cache hnodup habsent).evalDist_eq

noncomputable def programmedWarmedFixedChainKeygenReplayTable
    (chain : ChainIndex) : ProbComp ProgrammedFixedChainKeygenView := do
  let parameter ← Keygen.samplePublicParameter
  let secretView ← extractFixedChainSeeds chain allLeafIndices
  let secret := unflattenSecret secretView.2
  let trajectoryResult ← programmedFixedSeedChainTrajectoriesFromCache
    parameter secret chain (chainLength - 1) ∅ allLeafIndices
  let rootResult ← (simulateQ randomOracle
    (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
      OracleComp HashSpec Digest)).run trajectoryResult.2
  pure {
    publicKey := ⟨rootResult.1, parameter⟩
    secretKey := (SecretKey.withoutPrecomputation parameter secret)
    cache := rootResult.2
    table := keygenChainValueTable rootResult.2 (SecretKey.withoutPrecomputation parameter secret) chain
  }

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem evalDistEq_chronologicallyWarmedFixedChainKeygen_programmedReplay
    (chain : ChainIndex) :
    chronologicallyWarmedExtractedFixedChainKeygen chain =ᵈ
      programmedWarmedFixedChainKeygenReplayTable chain := by
  unfold chronologicallyWarmedExtractedFixedChainKeygen
    programmedWarmedFixedChainKeygenReplayTable
  refine EvalDistEq.bind_right _ fun parameter => ?_
  refine EvalDistEq.bind_right _ fun secretView => ?_
  let secret := unflattenSecret secretView.2
  let finish := fun trajectoryResult :
      List FullChainTrajectory × QueryCache HashSpec => do
    let rootResult ← (simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run trajectoryResult.2
    pure ({
      publicKey := ⟨rootResult.1, parameter⟩
      secretKey := (SecretKey.withoutPrecomputation parameter secret)
      cache := rootResult.2
      table := keygenChainValueTable rootResult.2
        (SecretKey.withoutPrecomputation parameter secret) chain
    } : ProgrammedFixedChainKeygenView)
  dsimp only
  simp only [bind_assoc]
  change Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
        (chainLength - 1) ∅ allLeafIndices >>= finish =ᵈ
      programmedFixedSeedChainTrajectoriesFromCache parameter secret chain
        (chainLength - 1) ∅ allLeafIndices >>= finish
  exact (evalDistEq_fixedSeedChainTrajectories_programmed parameter secret chain
    (chainLength - 1) le_rfl allLeafIndices ∅ allLeafIndices_nodup (by simp)).bind_left finish

noncomputable def programmedWarmedFixedChainKeygen
    (chain : ChainIndex) : ProbComp ProgrammedFixedChainKeygenView := do
  let parameter ← Keygen.samplePublicParameter
  let secretView ← extractFixedChainSeeds chain allLeafIndices
  let secret := unflattenSecret secretView.2
  let trajectoryResult ← programmedFixedSeedChainTrajectoriesFromCache
    parameter secret chain (chainLength - 1) ∅ allLeafIndices
  let rootResult ← (simulateQ randomOracle
    (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
      OracleComp HashSpec Digest)).run trajectoryResult.2
  pure {
    publicKey := ⟨rootResult.1, parameter⟩
    secretKey := (SecretKey.withoutPrecomputation parameter secret)
    cache := rootResult.2
    table := chainValueTableOfList trajectoryResult.1
  }

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem evalDistEq_programmedWarmedFixedChainKeygenReplayTable_explicit
    (chain : ChainIndex) :
    programmedWarmedFixedChainKeygenReplayTable chain =ᵈ
      programmedWarmedFixedChainKeygen chain := by
  unfold programmedWarmedFixedChainKeygenReplayTable
    programmedWarmedFixedChainKeygen
  refine EvalDistEq.bind_right _ fun parameter => ?_
  refine EvalDistEq.bind_right _ fun secretView => ?_
  let secret := unflattenSecret secretView.2
  refine EvalDistEq.bind_congr_of_support _ fun trajectoryResult hprogrammed => ?_
  have htrajectories :
      Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
        (chainLength - 1) ∅ allLeafIndices =ᵈ
      programmedFixedSeedChainTrajectoriesFromCache parameter secret chain
        (chainLength - 1) ∅ allLeafIndices :=
    evalDistEq_fixedSeedChainTrajectories_programmed parameter secret chain
      (chainLength - 1) le_rfl allLeafIndices ∅ allLeafIndices_nodup (by simp)
  have hactual : trajectoryResult ∈ support
      (Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
        (chainLength - 1) ∅ allLeafIndices) := by
    rw [support_eq_of_evalDistEq htrajectories]
    exact hprogrammed
  refine EvalDistEq.bind_congr_of_support _ fun rootResult hroot => ?_
  have hcacheLe : trajectoryResult.2 ≤ rootResult.2 :=
    CacheReplay.randomOracle_cache_le
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest) trajectoryResult.2 rootResult hroot
  have htable : chainValueTableOfList trajectoryResult.1 =
      keygenChainValueTable rootResult.2 (SecretKey.withoutPrecomputation parameter secret) chain :=
    Wots.fixedSeedChainTrajectoriesFromCache_table_eq_in_largerCache
      parameter secret chain trajectoryResult rootResult.2 hactual hcacheLe
  rw [htable]

theorem evalDistEq_chronologicallyWarmedFixedChainKeygen_programmed
    (chain : ChainIndex) :
    chronologicallyWarmedExtractedFixedChainKeygen chain =ᵈ
      programmedWarmedFixedChainKeygen chain :=
  (evalDistEq_chronologicallyWarmedFixedChainKeygen_programmedReplay chain).trans
    (evalDistEq_programmedWarmedFixedChainKeygenReplayTable_explicit chain)

theorem evalDistEq_actualFixedChainKeygen_programmedWarmed
    (chain : ChainIndex) :
    actualFixedChainKeygen chain =ᵈ programmedWarmedFixedChainKeygen chain :=
  (evalDistEq_actualFixedChainKeygen_chronologicallyWarmed chain).trans
    (evalDistEq_chronologicallyWarmedFixedChainKeygen_programmed chain)

/-- The output-measure form of `evalDistEq_actualFixedChainKeygen_programmedWarmed`. -/
theorem evalDist_actualFixedChainKeygen_eq_programmedWarmed
    [MeasurableSpace ProgrammedFixedChainKeygenView] (chain : ChainIndex) :
    𝒟[actualFixedChainKeygen chain] = 𝒟[programmedWarmedFixedChainKeygen chain] :=
  (evalDistEq_actualFixedChainKeygen_programmedWarmed chain).evalDist_eq

end Xmss.Generic
