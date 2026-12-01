import Xmss.Proof.Generic.CappedExecution.ChainRevealFiltering
import Xmss.Proof.Generic.ChainOraclePresampling
import Xmss.Proof.Common.UniformFiniteTable
import Xmss.Proof.Generic.CausalKeygenCoupling
import Xmss.Proof.Generic.CausalTreeCoupling

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace Xmss.Generic.CappedExecution

variable [Code]

abbrev GlobalChainValueIndex := ChainIndex × ChainValueIndex

noncomputable def globalKeygenChainValueTable
    (keygenCache : QueryCache HashSpec) (secretKey : SecretKey) :
    GlobalChainValueIndex → Digest := fun index =>
  keygenChainValueTable keygenCache secretKey index.1 index.2

noncomputable def globalChainInputProbe?
    (parameter : PublicParameter) (input : HashInput) :
    Option (GlobalChainValueIndex × Digest) :=
  if h : ∃ data : LeafIndex × ChainIndex × ChainStep × Digest,
      input = CacheView.chainInput parameter data.1 data.2.1
        data.2.2.1 data.2.2.2 then
    let data := h.choose
    some ((data.2.1, data.1, chainStepDigit data.2.2.1), data.2.2.2)
  else
    none

@[simp]
theorem globalChainInputProbe?_chainInput
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    globalChainInputProbe? parameter
      (CacheView.chainInput parameter leafIndex chain step value) =
      some ((chain, leafIndex, chainStepDigit step), value) := by
  unfold globalChainInputProbe?
  split
  · rename_i h
    let chosen := h.choose
    have hchosen := h.choose_spec
    have heq := (CacheView.chainInput_eq_iff parameter
      chosen.1 leafIndex chosen.2.1 chain chosen.2.2.1 step
        chosen.2.2.2 value).mp hchosen.symm
    obtain ⟨hleafIndex, hchain, hstep, hvalue⟩ := heq
    simp only
    rw [hleafIndex, hchain, hstep, hvalue]
  · rename_i h
    exact (h ⟨(leafIndex, chain, step, value), rfl⟩).elim

abbrev GlobalChainEdgeIndex := ChainIndex × ChainEdgeIndex

noncomputable local instance globalPresamplingSampleableTable :
    SampleableType (GlobalChainValueIndex → Digest) :=
  SampleableType.ofFintype (GlobalChainValueIndex → Digest)

noncomputable local instance globalPresamplingSampleableSeeds :
    SampleableType (LeafIndex → ChainIndex → Digest) :=
  SampleableType.ofFintype (LeafIndex → ChainIndex → Digest)

noncomputable local instance globalPresamplingSampleableEdges :
    SampleableType (GlobalChainEdgeIndex → Digest) :=
  SampleableType.ofFintype (GlobalChainEdgeIndex → Digest)

structure ProgrammedGlobalChainKeygenView where
  publicKey : PublicKey
  secretKey : SecretKey
  cache : QueryCache HashSpec
  table : GlobalChainValueIndex → Digest

def globalChainTableEdgeInput
    (parameter : PublicParameter) (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) : HashInput :=
  CacheView.chainInput parameter edge.2.1 edge.1 edge.2.2
    (table (edge.1, edge.2.1, chainStepDigit edge.2.2))

def globalChainTableEdgeTarget
    (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) : Digest :=
  table (edge.1, edge.2.1, chainStepNextDigit edge.2.2)

def GlobalChainTableEdgesMatch
    (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (table : GlobalChainValueIndex → Digest) : Prop :=
  ∀ edge, ∃ output,
    cache (globalChainTableEdgeInput parameter table edge) = some output ∧
      output = globalChainTableEdgeTarget table edge

theorem GlobalChainTableEdgesMatch.mono
    {cache larger : QueryCache HashSpec} {parameter : PublicParameter}
    {table : GlobalChainValueIndex → Digest}
    (hmatch : GlobalChainTableEdgesMatch cache parameter table)
    (hle : cache ≤ larger) :
    GlobalChainTableEdgesMatch larger parameter table := by
  intro edge
  obtain ⟨output, hcached, htarget⟩ := hmatch edge
  exact ⟨output, hle hcached, htarget⟩

def globalChainTableSeedTargets
    (table : GlobalChainValueIndex → Digest) : LeafIndex → ChainIndex → Digest :=
  fun leafIndex chain => table (chain, leafIndex, ⟨0, by simp [chainLength]⟩)

/-- A global chain table is equivalently all chain seeds and all positive edge coordinates. -/
def globalChainTableMaterialEquiv :
    (GlobalChainValueIndex → Digest) ≃
      ((LeafIndex → ChainIndex → Digest) × (GlobalChainEdgeIndex → Digest)) where
  toFun table := (globalChainTableSeedTargets table, globalChainTableEdgeTarget table)
  invFun material index :=
    if hzero : index.2.2.val = 0 then
      material.1 index.2.1 index.1
    else
      material.2
        (index.1, index.2.1, ⟨index.2.2.val - 1, by
          have hdigit := index.2.2.isLt
          omega⟩)
  left_inv table := by
    funext index
    by_cases hzero : index.2.2.val = 0
    · simp only [hzero, ↓reduceDIte, globalChainTableSeedTargets]
      apply congrArg table
      apply Prod.ext
      · rfl
      apply Prod.ext
      · rfl
      exact Fin.ext hzero.symm
    · simp only [hzero, ↓reduceDIte, globalChainTableEdgeTarget]
      apply congrArg table
      apply Prod.ext
      · rfl
      apply Prod.ext
      · rfl
      apply Fin.ext
      simp [chainStepNextDigit]
      omega
  right_inv material := by
    apply Prod.ext
    · funext leafIndex chain
      simp [globalChainTableSeedTargets]
    · funext edge
      simp only [globalChainTableEdgeTarget]
      have hpositive : (chainStepNextDigit edge.2.2).val ≠ 0 := by
        simp [chainStepNextDigit]
      simp only [hpositive, ↓reduceDIte]
      apply congrArg material.2
      apply Prod.ext
      · rfl
      apply Prod.ext
      · rfl
      apply Fin.ext
      simp [chainStepNextDigit]

noncomputable def independentGlobalChainTableMaterial :
    ProbComp ((LeafIndex → ChainIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest)) :=
  Prod.mk <$> ($ᵗ (LeafIndex → ChainIndex → Digest)) <*>
    ($ᵗ (GlobalChainEdgeIndex → Digest))

theorem evalDistEq_split_uniformGlobalChainTable_independent :
    globalChainTableMaterialEquiv <$>
        ($ᵗ (GlobalChainValueIndex → Digest)) =ᵈ
      independentGlobalChainTableMaterial := by
  rw [independentGlobalChainTableMaterial, ← _root_.uniformSample_prod]
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective
    globalChainTableMaterialEquiv.bijective

noncomputable def allChains : List ChainIndex :=
  Finset.univ.toList

theorem allChains_nodup : allChains.Nodup := by
  exact Finset.nodup_toList _

theorem mem_allChains (chain : ChainIndex) : chain ∈ allChains := by
  simp [allChains]

noncomputable def actualGlobalChainKeygen :
    ProbComp ProgrammedGlobalChainKeygenView := do
  let keyResult ← (simulateQ romImpl Keygen.keygen).run ∅
  return {
    publicKey := keyResult.1.1
    secretKey := keyResult.1.2
    cache := keyResult.2
    table := globalKeygenChainValueTable keyResult.2 keyResult.1.2
  }

theorem actualGlobalChainKeygen_support_table
    (result : ProgrammedGlobalChainKeygenView)
    (hresult : result ∈ support actualGlobalChainKeygen) :
    globalKeygenChainValueTable result.cache result.secretKey = result.table := by
  unfold actualGlobalChainKeygen at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨keyResult, _hkeyResult, hpure⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  rfl

noncomputable def explicitGlobalChainKeygen :
    ProbComp ProgrammedGlobalChainKeygenView := do
  let parameter ← Keygen.samplePublicParameter
  let secret ← Keygen.sampleSecret
  let rootResult ← (simulateQ randomOracle
    (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
      OracleComp HashSpec Digest)).run ∅
  let secretKey : SecretKey := (SecretKey.withoutPrecomputation parameter secret)
  return {
    publicKey := ⟨rootResult.1, parameter⟩
    secretKey
    cache := rootResult.2
    table := globalKeygenChainValueTable rootResult.2 secretKey
  }

theorem evalDistEq_actualGlobalChainKeygen_explicit :
    actualGlobalChainKeygen =ᵈ explicitGlobalChainKeygen := by
  unfold actualGlobalChainKeygen explicitGlobalChainKeygen Keygen.keygen
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure, bind_assoc, pure_bind]
  have hparameter :
      (simulateQ romImpl
        (liftM Keygen.samplePublicParameter)).run ∅ =
        (fun parameter => (parameter, ∅)) <$>
          Keygen.samplePublicParameter := by
    simpa only [romImpl] using
      (roSim.run_liftM
        (randomOracle : QueryImpl HashSpec
          (StateT (QueryCache HashSpec) ProbComp))
        Keygen.samplePublicParameter ∅)
  rw [hparameter]
  simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun parameter => ?_
  have hsecret :
      (simulateQ romImpl (liftM Keygen.sampleSecret)).run ∅ =
        (fun secret => (secret, ∅)) <$> Keygen.sampleSecret := by
    simpa only [romImpl] using
      (roSim.run_liftM
        (randomOracle : QueryImpl HashSpec
          (StateT (QueryCache HashSpec) ProbComp))
        Keygen.sampleSecret ∅)
  rw [hsecret]
  simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun secret => ?_
  have htree :
      simulateQ romImpl
          (liftM (Merkle.treeNode parameter secret treeHeight
            Merkle.rootNode : OracleComp HashSpec Digest)) =
        simulateQ
          (randomOracle : QueryImpl HashSpec
            (StateT (QueryCache HashSpec) ProbComp))
          (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest) := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec
        (StateT (QueryCache HashSpec) ProbComp))
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)
  rw [htree]

def trajectoryChainSteps : List ChainStep :=
  (List.ofFn (id : ChainStep → ChainStep)).reverse

omit [Code] in
theorem trajectoryChainSteps_nodup : trajectoryChainSteps.Nodup := by
  unfold trajectoryChainSteps
  rw [List.nodup_reverse]
  exact List.nodup_ofFn.mpr Function.injective_id

omit [Code] in
theorem mem_trajectoryChainSteps (step : ChainStep) :
    step ∈ trajectoryChainSteps := by
  simp [trajectoryChainSteps]

omit [Code] in
theorem trajectoryChainSteps_length :
    trajectoryChainSteps.length = chainLength - 1 := by
  simp [trajectoryChainSteps, ChainStep]

noncomputable def globalTrajectoryEdgeOrder : List GlobalChainEdgeIndex :=
  allChains ×ˢ (allLeafIndices ×ˢ trajectoryChainSteps)

theorem globalTrajectoryEdgeOrder_nodup :
    globalTrajectoryEdgeOrder.Nodup := by
  exact allChains_nodup.product
    (allLeafIndices_nodup.product trajectoryChainSteps_nodup)

theorem mem_globalTrajectoryEdgeOrder (edge : GlobalChainEdgeIndex) :
    edge ∈ globalTrajectoryEdgeOrder := by
  rcases edge with ⟨chain, leafIndex, step⟩
  exact List.mem_product.mpr ⟨mem_allChains chain,
    List.mem_product.mpr ⟨mem_allLeafIndices leafIndex,
      mem_trajectoryChainSteps step⟩⟩

theorem globalTrajectoryEdgeOrder_length :
    globalTrajectoryEdgeOrder.length =
      allChains.length * (allLeafIndices.length * (chainLength - 1)) := by
  rw [globalTrajectoryEdgeOrder, List.length_product,
    List.length_product, trajectoryChainSteps_length]

noncomputable def independentGlobalChainValueTable :
    ProbComp (GlobalChainValueIndex → Digest) :=
  $ᵗ (GlobalChainValueIndex → Digest)

abbrev AllChainTrajectories := ChainIndex → List FullChainTrajectory

noncomputable def globalChainValueTableOfTrajectories
    (trajectories : AllChainTrajectories) :
    GlobalChainValueIndex → Digest := fun index =>
  chainValueTableOfList (trajectories index.1) index.2

noncomputable def Wots.allChainTrajectoriesFromCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    QueryCache HashSpec → List ChainIndex →
      ProbComp (AllChainTrajectories × QueryCache HashSpec)
  | cache, [] => pure (fun _ => [], cache)
  | cache, chain :: chains => do
      let first ← Wots.fixedSeedChainTrajectoriesFromCache parameter secret
        chain (chainLength - 1) cache allLeafIndices
      let rest ← Wots.allChainTrajectoriesFromCache parameter secret
        first.2 chains
      pure (Function.update rest.1 chain first.1, rest.2)

@[simp]
theorem Wots.allChainTrajectoriesFromCache_nil
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (cache : QueryCache HashSpec) :
    Wots.allChainTrajectoriesFromCache parameter secret cache [] =
      pure (fun _ => [], cache) := rfl

theorem Wots.allChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (cache : QueryCache HashSpec) (chain : ChainIndex)
    (chains : List ChainIndex) :
    Wots.allChainTrajectoriesFromCache parameter secret cache
      (chain :: chains) = (do
        let first ← Wots.fixedSeedChainTrajectoriesFromCache parameter secret
          chain (chainLength - 1) cache allLeafIndices
        let rest ← Wots.allChainTrajectoriesFromCache parameter secret
          first.2 chains
        pure (Function.update rest.1 chain first.1, rest.2)) := rfl

set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
theorem Wots.allChainTrajectoriesFromCache_support_info
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec)
      (result : AllChainTrajectories × QueryCache HashSpec),
      chains.Nodup →
      result ∈ support
        (Wots.allChainTrajectoriesFromCache parameter secret cache chains) →
      cache ≤ result.2 ∧
        ∀ chain ∈ chains,
          (result.1 chain).length = lifetime ∧
            ∀ largerCache : QueryCache HashSpec, result.2 ≤ largerCache →
            List.Forall₂
              (fun leafIndex trajectory =>
                evalWithAnswerFn (CacheReplay.answerFn largerCache)
                  (Wots.chainTrajectory parameter leafIndex chain 0
                    (chainLength - 1) (secret leafIndex chain)) = trajectory)
              allLeafIndices (result.1 chain) := by
  intro chains
  induction chains with
  | nil =>
      intro cache result _hnodup hresult
      simp only [Wots.allChainTrajectoriesFromCache_nil, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨le_rfl, by simp⟩
  | cons chain chains ih =>
      intro cache result hnodup hresult
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [Wots.allChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      have hfirstInfo :=
        Wots.fixedSeedChainTrajectoriesFromCache_support_info parameter
          secret chain (chainLength - 1) allLeafIndices cache first hfirst
      have hrestInfo := ih first.2 rest htailNodup hrest
      constructor
      · exact hfirstInfo.1.trans hrestInfo.1
      · intro selected hselected
        by_cases heq : selected = chain
        · subst selected
          simp only [Function.update_self]
          constructor
          · simpa [allLeafIndices_length] using hfirstInfo.2.1
          · intro largerCache hlarger
            exact
              Wots.fixedSeedChainTrajectoriesFromCache_replay_in_largerCache
                parameter secret chain (chainLength - 1) allLeafIndices cache first
                  largerCache hfirst (hrestInfo.1.trans hlarger)
        · have htail : selected ∈ chains := by
            simpa [heq] using hselected
          simp only [Function.update_of_ne heq]
          exact hrestInfo.2 selected htail

theorem chainValueTableOfList_eq_keygenChainValueTable_of_replay
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (cache : QueryCache HashSpec)
    (trajectories : List FullChainTrajectory)
    (hlength : trajectories.length = lifetime)
    (hreplay : List.Forall₂
      (fun leafIndex trajectory =>
        evalWithAnswerFn (CacheReplay.answerFn cache)
          (Wots.chainTrajectory parameter leafIndex chain 0
            (chainLength - 1) (secret leafIndex chain)) = trajectory)
      allLeafIndices trajectories) :
    chainValueTableOfList trajectories =
      keygenChainValueTable cache (SecretKey.withoutPrecomputation parameter secret) chain := by
  funext index
  unfold chainValueTableOfList
  split
  · rename_i htableLength
    let position := leafIndexPosition index.1
    have htrajectoryPosition : position.val < trajectories.length := by
      rw [← htableLength]
      exact position.isLt
    have hpair := hreplay.get position.isLt htrajectoryPosition
    have hleafIndex : allLeafIndices.get position = index.1 :=
      allLeafIndices_get_leafIndexPosition index.1
    rw [hleafIndex] at hpair
    have hvalue := congrArg
      (fun trajectory : FullChainTrajectory =>
        trajectory[index.2.val]'(by
          have hdigit := index.2.isLt
          omega)) hpair
    rw [Wots.chainTrajectory_getElem] at hvalue
    exact hvalue.symm
  · rename_i htableLength
    exact (htableLength (allLeafIndices_length.trans hlength.symm)).elim

theorem Wots.allChainTrajectoriesFromCache_globalTable_eq
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (result : AllChainTrajectories × QueryCache HashSpec)
    (largerCache : QueryCache HashSpec)
    (hresult : result ∈ support
      (Wots.allChainTrajectoriesFromCache parameter secret ∅ allChains))
    (hle : result.2 ≤ largerCache) :
    globalChainValueTableOfTrajectories result.1 =
      globalKeygenChainValueTable largerCache (SecretKey.withoutPrecomputation parameter secret) := by
  have hinfo := Wots.allChainTrajectoriesFromCache_support_info parameter
    secret allChains ∅ result allChains_nodup hresult
  funext index
  have hchainInfo := hinfo.2 index.1 (mem_allChains index.1)
  have hlocal := chainValueTableOfList_eq_keygenChainValueTable_of_replay
    parameter secret index.1 largerCache (result.1 index.1) hchainInfo.1
      (hchainInfo.2 largerCache hle)
  exact congrFun hlocal index.2

def AllChainAddressesAbsent
    (parameter : PublicParameter) (chains : List ChainIndex)
    (cache : QueryCache HashSpec) : Prop :=
  ∀ chain ∈ chains, ∀ leafIndex step input,
    AtHashAddress parameter (.chain leafIndex chain step) input →
      cache input = none

set_option maxRecDepth 100000 in
theorem Wots.fixedSeedChainTrajectories_preserves_otherChain_none
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (selected other : ChainIndex) (hne : selected ≠ other)
    (steps : Nat) (leafIndices : List LeafIndex) (cache : QueryCache HashSpec)
    (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec)
    (hresult : result ∈ support
      (Wots.fixedSeedChainTrajectoriesFromCache parameter secret selected
        steps cache leafIndices))
    (leafIndex : LeafIndex) (step : ChainStep) (input : HashInput)
    (haddress : AtHashAddress parameter (.chain leafIndex other step) input)
    (habsent : cache input = none) :
    result.2 input = none := by
  induction leafIndices generalizing cache result with
  | nil =>
      simp only [Wots.fixedSeedChainTrajectoriesFromCache_nil,
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact habsent
  | cons firstLeafIndex leafIndices ih =>
      rw [Wots.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      apply ih first.2 rest hrest
      apply CacheReplay.cache_none_of_zero_query_bound
        (Wots.chainTrajectory parameter firstLeafIndex selected 0 steps
          (secret firstLeafIndex selected)) input cache first.2 first.1
      · apply OracleComp.IsQueryBoundP.of_imp
          (p' := AtHashAddress parameter (.chain leafIndex other step))
        · intro candidate heq
          subst candidate
          exact haddress
        · apply Wots.chainTrajectory_queryBound_zero_of_avoids
          intro offset hoffset hvalid heq
          simp only [HashDomain.chain.injEq] at heq
          exact hne heq.2.1
      · exact habsent
      · exact hfirst

noncomputable def programmedAllChainTrajectoriesFromCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    QueryCache HashSpec → List ChainIndex →
      ProbComp (AllChainTrajectories × QueryCache HashSpec)
  | cache, [] => pure (fun _ => [], cache)
  | cache, chain :: chains => do
      let first ← programmedFixedSeedChainTrajectoriesFromCache parameter secret
        chain (chainLength - 1) cache allLeafIndices
      let rest ← programmedAllChainTrajectoriesFromCache parameter secret
        first.2 chains
      pure (Function.update rest.1 chain first.1, rest.2)

@[simp]
theorem programmedAllChainTrajectoriesFromCache_nil
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (cache : QueryCache HashSpec) :
    programmedAllChainTrajectoriesFromCache parameter secret cache [] =
      pure (fun _ => [], cache) := rfl

theorem programmedAllChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (cache : QueryCache HashSpec) (chain : ChainIndex)
    (chains : List ChainIndex) :
    programmedAllChainTrajectoriesFromCache parameter secret cache
      (chain :: chains) = (do
        let first ← programmedFixedSeedChainTrajectoriesFromCache parameter
          secret chain (chainLength - 1) cache allLeafIndices
        let rest ← programmedAllChainTrajectoriesFromCache parameter secret
          first.2 chains
        pure (Function.update rest.1 chain first.1, rest.2)) := rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem evalDistEq_allChainTrajectories_programmed
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec),
      chains.Nodup → AllChainAddressesAbsent parameter chains cache →
      Wots.allChainTrajectoriesFromCache parameter secret cache chains =ᵈ
        programmedAllChainTrajectoriesFromCache parameter secret cache chains := by
  intro chains
  induction chains with
  | nil =>
      intro cache _hnodup _habsent
      exact EvalDistEq.rfl
  | cons chain chains ih =>
      intro cache hnodup habsent
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [Wots.allChainTrajectoriesFromCache_cons,
        programmedAllChainTrajectoriesFromCache_cons]
      let actualFirst := Wots.fixedSeedChainTrajectoriesFromCache parameter
        secret chain (chainLength - 1) cache allLeafIndices
      let programmedFirst := programmedFixedSeedChainTrajectoriesFromCache
        parameter secret chain (chainLength - 1) cache allLeafIndices
      have hfirst : actualFirst =ᵈ programmedFirst := by
        apply evalDistEq_fixedSeedChainTrajectories_programmed parameter secret
          chain (chainLength - 1) le_rfl allLeafIndices cache allLeafIndices_nodup
        intro leafIndex _hleafIndex step input haddress
        exact habsent chain (by simp) leafIndex step input haddress
      refine (hfirst.bind_left _).trans
        (EvalDistEq.bind_congr_of_support _ fun first hfirstProgrammed => ?_)
      have hfirstActual : first ∈ support actualFirst := by
        rw [OracleComp.support_eq_of_evalDistEq hfirst]
        exact hfirstProgrammed
      have htailAbsent : AllChainAddressesAbsent parameter chains first.2 := by
        intro later hlater leafIndex step input haddress
        apply Wots.fixedSeedChainTrajectories_preserves_otherChain_none
          parameter secret chain later
        · intro heq
          subst later
          exact hnotMem hlater
        · exact hfirstActual
        · exact haddress
        · exact habsent later (by simp [hlater]) leafIndex step input haddress
      exact (ih first.2 htailNodup htailAbsent).bind_left _

noncomputable def uniformTrajectoryFromSeed :
    (steps : Nat) → Digest → ProbComp (Vector Digest (steps + 1))
  | 0, seed => pure (Vector.ofFn fun _ => seed)
  | steps + 1, seed => do
      let prior ← uniformTrajectoryFromSeed steps seed
      let next ← $ᵗ Digest
      pure (prior.push next)

omit [Code] in
@[simp]
theorem uniformTrajectoryFromSeed_zero (seed : Digest) :
    uniformTrajectoryFromSeed 0 seed =
      pure (Vector.ofFn fun _ => seed) := rfl

omit [Code] in
theorem uniformTrajectoryFromSeed_succ (steps : Nat) (seed : Digest) :
    uniformTrajectoryFromSeed (steps + 1) seed = (do
      let prior ← uniformTrajectoryFromSeed steps seed
      let next ← $ᵗ Digest
      pure (prior.push next)) := rfl

def trajectoryTailTape {steps : Nat}
    (trajectory : Vector Digest (steps + 1)) : List Digest :=
  trajectory.toList.drop 1

omit [Code] in
@[simp]
theorem trajectoryTailTape_ofFn_seed (seed : Digest) :
    trajectoryTailTape (Vector.ofFn fun _ : Fin 1 => seed) = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp [trajectoryTailTape]

omit [Code] in
theorem trajectoryTailTape_push {steps : Nat}
    (trajectory : Vector Digest (steps + 1)) (next : Digest) :
    trajectoryTailTape (trajectory.push next) =
      trajectoryTailTape trajectory ++ [next] := by
  unfold trajectoryTailTape
  rw [Vector.toList_push, List.drop_append_of_le_length]
  simp

omit [Code] in
theorem evalDistEq_uniformTrajectoryFromSeed_tailTape
    (steps : Nat) (seed : Digest) :
    trajectoryTailTape <$> uniformTrajectoryFromSeed steps seed =ᵈ
      uniformSnocList Digest steps := by
  induction steps with
  | zero => simp [uniformSnocList]
  | succ steps ih =>
      rw [uniformTrajectoryFromSeed_succ, uniformSnocList]
      simp only [map_bind, bind_pure_comp]
      calc
        _ = (uniformTrajectoryFromSeed steps seed >>= fun prior =>
              ($ᵗ Digest) >>= fun next =>
              pure (trajectoryTailTape prior ++ [next])) := by
          simp [trajectoryTailTape_push]
        _ = ((trajectoryTailTape <$>
              uniformTrajectoryFromSeed steps seed) >>= fun prior =>
            ($ᵗ Digest) >>= fun next =>
            pure (prior ++ [next])) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ _ := ih.bind_left _

def trajectoryDrawTape {steps : Nat}
    (trajectory : Vector Digest (steps + 1)) : List Digest :=
  (trajectoryTailTape trajectory).reverse

omit [Code] in
theorem trajectoryDrawTape_ofDigitTable (values : Digit → Digest) :
    trajectoryDrawTape (FullChainTrajectory.ofDigitTable values) =
      trajectoryChainSteps.map
        (fun step => values (chainStepNextDigit step)) := by
  unfold trajectoryDrawTape trajectoryTailTape trajectoryChainSteps
    FullChainTrajectory.ofDigitTable
  rw [Vector.toList_ofFn, List.ofFn_succ]
  simp only [List.drop]
  rw [List.map_reverse]
  congr 1

omit [Code] in
theorem evalDistEq_uniformTrajectoryFromSeed_drawTape
    (steps : Nat) (seed : Digest) :
    trajectoryDrawTape <$> uniformTrajectoryFromSeed steps seed =ᵈ
      OracleComp.drawList ($ᵗ Digest) steps := by
  calc
    _ = List.reverse <$>
          (trajectoryTailTape <$> uniformTrajectoryFromSeed steps seed) := by
      rw [Functor.map_map]
      rfl
    _ =ᵈ List.reverse <$> uniformSnocList Digest steps :=
      (evalDistEq_uniformTrajectoryFromSeed_tailTape steps seed).map _
    _ =ᵈ List.reverse <$>
          (List.reverse <$> OracleComp.drawList ($ᵗ Digest) steps) :=
      (evalDistEq_uniformSnocList_reverse_drawList Digest steps).map _
    _ = OracleComp.drawList ($ᵗ Digest) steps := by
      simp [Functor.map_map]

omit [Code] in
theorem drawList_append (firstLength secondLength : Nat) :
    (do
      let first ← OracleComp.drawList ($ᵗ Digest) firstLength
      let second ← OracleComp.drawList ($ᵗ Digest) secondLength
      pure (first ++ second)) =
      OracleComp.drawList ($ᵗ Digest) (firstLength + secondLength) := by
  induction firstLength with
  | zero => simp [OracleComp.drawList]
  | succ firstLength ih =>
      calc
        (do
            let first ← OracleComp.drawList ($ᵗ Digest) (firstLength + 1)
            let second ← OracleComp.drawList ($ᵗ Digest) secondLength
            pure (first ++ second)) =
            (do
              let head ← $ᵗ Digest
              let tail ← (do
                let first ← OracleComp.drawList ($ᵗ Digest) firstLength
                let second ← OracleComp.drawList ($ᵗ Digest) secondLength
                pure (first ++ second))
              pure (head :: tail)) := by
          simp [OracleComp.drawList, bind_assoc]
        _ = (do
              let head ← $ᵗ Digest
              let tail ← OracleComp.drawList ($ᵗ Digest)
                (firstLength + secondLength)
              pure (head :: tail)) := by
          rw [ih]
        _ = OracleComp.drawList ($ᵗ Digest)
              ((firstLength + secondLength) + 1) := rfl
        _ = OracleComp.drawList ($ᵗ Digest)
              ((firstLength + 1) + secondLength) := by
          congr 1
          omega

theorem evalDistEq_programmedChainExtension_fst
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (values : Vector Digest (n + 1))
    (cache : QueryCache HashSpec) :
    Prod.fst <$>
        programmedChainExtension parameter leafIndex chain step values cache =ᵈ
      (fun next : Digest => values.push next) <$> ($ᵗ Digest) := by
  simp [programmedChainExtension]

set_option maxRecDepth 100000 in
theorem evalDistEq_programmedChainTrajectory_fst_uniform
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position : Nat) : ∀ (steps : Nat) (seed : Digest)
      (cache : QueryCache HashSpec),
      position + steps ≤ chainLength - 1 →
      Prod.fst <$>
          programmedChainTrajectory parameter leafIndex chain position steps seed
            cache =ᵈ
        uniformTrajectoryFromSeed steps seed := by
  intro steps
  induction steps with
  | zero =>
      intro seed cache _hsteps
      simp [programmedChainTrajectory]
  | succ steps ih =>
      intro seed cache hsteps
      have hvalid : position + steps < chainLength - 1 := by omega
      simp only [programmedChainTrajectory, hvalid, ↓reduceDIte, map_bind]
      let prior := programmedChainTrajectory parameter leafIndex chain position
        steps seed cache
      calc
        _ =ᵈ (prior >>= fun priorResult =>
              (fun next : Digest => priorResult.1.push next) <$>
                ($ᵗ Digest)) :=
          EvalDistEq.bind_right _ fun priorResult =>
            evalDistEq_programmedChainExtension_fst parameter leafIndex chain
              ⟨position + steps, hvalid⟩ priorResult.1 priorResult.2
        _ = ((Prod.fst <$> prior) >>= fun priorValues =>
              (fun next : Digest => priorValues.push next) <$>
                ($ᵗ Digest)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (uniformTrajectoryFromSeed steps seed >>=
              fun priorValues =>
              (fun next : Digest => priorValues.push next) <$>
                ($ᵗ Digest)) :=
          (ih seed cache (by omega)).bind_left _
        _ = uniformTrajectoryFromSeed (steps + 1) seed := by
          simp [uniformTrajectoryFromSeed_succ, map_eq_bind_pure_comp]

noncomputable def uniformFixedChainTrajectories
    (secret : LeafIndex → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) : List LeafIndex →
      ProbComp (List (Vector Digest (steps + 1)))
  | [] => pure []
  | leafIndex :: leafIndices => do
      let first ← uniformTrajectoryFromSeed steps (secret leafIndex chain)
      let rest ← uniformFixedChainTrajectories secret chain steps leafIndices
      pure (first :: rest)

@[simp]
theorem uniformFixedChainTrajectories_nil
    (secret : LeafIndex → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) :
    uniformFixedChainTrajectories secret chain steps [] = pure [] := rfl

theorem uniformFixedChainTrajectories_cons
    (secret : LeafIndex → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) (leafIndex : LeafIndex) (leafIndices : List LeafIndex) :
    uniformFixedChainTrajectories secret chain steps (leafIndex :: leafIndices) = (do
      let first ← uniformTrajectoryFromSeed steps (secret leafIndex chain)
      let rest ← uniformFixedChainTrajectories secret chain steps leafIndices
      pure (first :: rest)) := rfl

def fixedChainTrajectoryDrawTape {steps : Nat}
    (trajectories : List (Vector Digest (steps + 1))) : List Digest :=
  trajectories.flatMap trajectoryDrawTape

theorem evalDistEq_uniformFixedChainTrajectories_drawTape
    (secret : LeafIndex → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) : ∀ leafIndices : List LeafIndex,
    fixedChainTrajectoryDrawTape <$>
        uniformFixedChainTrajectories secret chain steps leafIndices =ᵈ
      OracleComp.drawList ($ᵗ Digest) (leafIndices.length * steps) := by
  intro leafIndices
  induction leafIndices with
  | nil => simp [fixedChainTrajectoryDrawTape, OracleComp.drawList]
  | cons leafIndex leafIndices ih =>
      rw [uniformFixedChainTrajectories_cons]
      simp only [map_bind, bind_pure_comp]
      calc
        _ = (uniformTrajectoryFromSeed steps
              (secret leafIndex chain) >>= fun first =>
            uniformFixedChainTrajectories secret chain steps leafIndices >>=
              fun rest =>
            pure (trajectoryDrawTape first ++
              fixedChainTrajectoryDrawTape rest)) := by
          simp [fixedChainTrajectoryDrawTape]
        _ = ((trajectoryDrawTape <$>
              uniformTrajectoryFromSeed steps (secret leafIndex chain)) >>=
            fun first =>
            (fixedChainTrajectoryDrawTape <$>
              uniformFixedChainTrajectories secret chain steps leafIndices) >>=
            fun rest => pure (first ++ rest)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (OracleComp.drawList ($ᵗ Digest) steps >>= fun first =>
            OracleComp.drawList ($ᵗ Digest) (leafIndices.length * steps) >>=
              fun rest => pure (first ++ rest)) :=
          (evalDistEq_uniformTrajectoryFromSeed_drawTape steps
              (secret leafIndex chain)).bind
            fun _ => ih.bind_left _
        _ = OracleComp.drawList ($ᵗ Digest)
              (steps + leafIndices.length * steps) := by
          rw [drawList_append]
        _ = OracleComp.drawList ($ᵗ Digest)
              ((leafIndex :: leafIndices).length * steps) := by
          congr 1
          simp only [List.length_cons]
          simp [Nat.add_mul, Nat.add_comm]

set_option maxRecDepth 100000 in
theorem evalDistEq_programmedFixedChainTrajectories_fst_uniform
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    ∀ (leafIndices : List LeafIndex) (cache : QueryCache HashSpec),
      Prod.fst <$>
          programmedFixedSeedChainTrajectoriesFromCache parameter secret chain
            steps cache leafIndices =ᵈ
        uniformFixedChainTrajectories secret chain steps leafIndices := by
  intro leafIndices
  induction leafIndices with
  | nil =>
      intro cache
      exact EvalDistEq.rfl
  | cons leafIndex leafIndices ih =>
      intro cache
      rw [programmedFixedSeedChainTrajectoriesFromCache_cons,
        uniformFixedChainTrajectories_cons]
      simp only [map_bind, bind_pure_comp]
      let firstProgram := programmedChainTrajectory parameter leafIndex chain 0
        steps (secret leafIndex chain) cache
      calc
        _ =ᵈ (firstProgram >>= fun first =>
              uniformFixedChainTrajectories secret chain steps leafIndices >>=
                fun rest =>
              pure (first.1 :: rest)) := by
          refine EvalDistEq.bind_right _ fun first => ?_
          calc
            _ = (fun rest => first.1 :: rest) <$>
                  (Prod.fst <$>
                    programmedFixedSeedChainTrajectoriesFromCache parameter
                      secret chain steps first.2 leafIndices) := by
              simp [map_eq_bind_pure_comp, bind_assoc]
            _ =ᵈ (fun rest => first.1 :: rest) <$>
                  uniformFixedChainTrajectories secret chain steps leafIndices :=
              (ih first.2).map _
            _ = _ := by
              simp [map_eq_bind_pure_comp]
        _ = ((Prod.fst <$> firstProgram) >>= fun first =>
              uniformFixedChainTrajectories secret chain steps leafIndices >>=
                fun rest =>
              pure (first :: rest)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (uniformTrajectoryFromSeed steps (secret leafIndex chain) >>=
              fun first =>
              uniformFixedChainTrajectories secret chain steps leafIndices >>=
                fun rest =>
              pure (first :: rest)) :=
          (evalDistEq_programmedChainTrajectory_fst_uniform parameter leafIndex
            chain 0 steps (secret leafIndex chain) cache
              (by simpa using hsteps)).bind_left _
        _ = _ := by simp [map_eq_bind_pure_comp]

noncomputable def uniformAllChainTrajectories
    (secret : LeafIndex → ChainIndex → Digest) :
    List ChainIndex → ProbComp AllChainTrajectories
  | [] => pure (fun _ => [])
  | chain :: chains => do
      let first ← uniformFixedChainTrajectories secret chain
        (chainLength - 1) allLeafIndices
      let rest ← uniformAllChainTrajectories secret chains
      pure (Function.update rest chain first)

@[simp]
theorem uniformAllChainTrajectories_nil
    (secret : LeafIndex → ChainIndex → Digest) :
    uniformAllChainTrajectories secret [] = pure (fun _ => []) := rfl

theorem uniformAllChainTrajectories_cons
    (secret : LeafIndex → ChainIndex → Digest) (chain : ChainIndex)
    (chains : List ChainIndex) :
    uniformAllChainTrajectories secret (chain :: chains) = (do
      let first ← uniformFixedChainTrajectories secret chain
        (chainLength - 1) allLeafIndices
      let rest ← uniformAllChainTrajectories secret chains
      pure (Function.update rest chain first)) := rfl

omit [Code] in
theorem uniformTrajectoryFromSeed_support_first :
    ∀ (steps : Nat) (seed : Digest)
      (trajectory : Vector Digest (steps + 1)),
      trajectory ∈ support (uniformTrajectoryFromSeed steps seed) →
      trajectory[0]'(by omega) = seed := by
  intro steps
  induction steps with
  | zero =>
      intro seed trajectory htrajectory
      simp only [uniformTrajectoryFromSeed_zero, support_pure,
        Set.mem_singleton_iff] at htrajectory
      subst trajectory
      rw [Vector.getElem_ofFn]
  | succ steps ih =>
      intro seed trajectory htrajectory
      rw [uniformTrajectoryFromSeed_succ, mem_support_bind_iff] at htrajectory
      obtain ⟨prior, hprior, hnext⟩ := htrajectory
      rw [mem_support_bind_iff] at hnext
      obtain ⟨next, _hnext, hpure⟩ := hnext
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst trajectory
      rw [Vector.getElem_push_lt (by omega)]
      exact ih seed prior hprior

theorem uniformFixedChainTrajectories_support_info
    (secret : LeafIndex → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) : ∀ (leafIndices : List LeafIndex)
      (trajectories : List (Vector Digest (steps + 1))),
      trajectories ∈ support
        (uniformFixedChainTrajectories secret chain steps leafIndices) →
      trajectories.length = leafIndices.length ∧
        List.Forall₂
          (fun leafIndex trajectory =>
            trajectory[0]'(by omega) = secret leafIndex chain)
          leafIndices trajectories := by
  intro leafIndices
  induction leafIndices with
  | nil =>
      intro trajectories htrajectories
      simp only [uniformFixedChainTrajectories_nil, support_pure,
        Set.mem_singleton_iff] at htrajectories
      subst trajectories
      exact ⟨rfl, List.Forall₂.nil⟩
  | cons leafIndex leafIndices ih =>
      intro trajectories htrajectories
      rw [uniformFixedChainTrajectories_cons,
        mem_support_bind_iff] at htrajectories
      obtain ⟨first, hfirst, hrest⟩ := htrajectories
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst trajectories
      have hrestInfo := ih rest hrest
      constructor
      · simp [hrestInfo.1]
      · exact List.Forall₂.cons
          (uniformTrajectoryFromSeed_support_first steps
            (secret leafIndex chain) first hfirst)
          hrestInfo.2

theorem uniformAllChainTrajectories_support_info
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (trajectories : AllChainTrajectories),
      chains.Nodup →
      trajectories ∈ support (uniformAllChainTrajectories secret chains) →
      ∀ chain ∈ chains,
        (trajectories chain).length = lifetime ∧
          List.Forall₂
            (fun leafIndex trajectory =>
              trajectory[0]'(by omega) = secret leafIndex chain)
            allLeafIndices (trajectories chain) := by
  intro chains
  induction chains with
  | nil => simp
  | cons chain chains ih =>
      intro trajectories hnodup htrajectories
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [uniformAllChainTrajectories_cons,
        mem_support_bind_iff] at htrajectories
      obtain ⟨first, hfirst, hrest⟩ := htrajectories
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst trajectories
      have hfirstInfo := uniformFixedChainTrajectories_support_info secret
        chain (chainLength - 1) allLeafIndices first hfirst
      have hrestInfo := ih rest htailNodup hrest
      intro selected hselected
      by_cases heq : selected = chain
      · subst selected
        simp only [Function.update_self]
        exact ⟨by simpa [allLeafIndices_length] using hfirstInfo.1,
          hfirstInfo.2⟩
      · have htail : selected ∈ chains := by
          simpa [heq] using hselected
        simp only [Function.update_of_ne heq]
        exact hrestInfo selected htail

theorem chainValueTableOfList_zero_eq_of_forall₂
    (secret : LeafIndex → ChainIndex → Digest) (chain : ChainIndex)
    (trajectories : List FullChainTrajectory)
    (hlength : trajectories.length = lifetime)
    (hseeds : List.Forall₂
      (fun leafIndex trajectory =>
        trajectory[0]'(by simp [chainLength]) = secret leafIndex chain)
      allLeafIndices trajectories) (leafIndex : LeafIndex) :
    chainValueTableOfList trajectories
        (leafIndex, ⟨0, by simp [chainLength]⟩) =
      secret leafIndex chain := by
  unfold chainValueTableOfList
  split
  · rename_i htableLength
    let position := leafIndexPosition leafIndex
    have htrajectoryPosition : position.val < trajectories.length := by
      rw [← htableLength]
      exact position.isLt
    have hpair := hseeds.get position.isLt htrajectoryPosition
    have hleafIndex : allLeafIndices.get position = leafIndex :=
      allLeafIndices_get_leafIndexPosition leafIndex
    rw [hleafIndex] at hpair
    simpa [FullChainTrajectory.toDigitTable] using hpair
  · rename_i htableLength
    exact (htableLength (allLeafIndices_length.trans hlength.symm)).elim

theorem uniformAllChainTrajectories_support_seeds
    (secret : LeafIndex → ChainIndex → Digest)
    (trajectories : AllChainTrajectories)
    (htrajectories : trajectories ∈ support
      (uniformAllChainTrajectories secret allChains)) :
    globalChainTableSeedTargets
        (globalChainValueTableOfTrajectories trajectories) = secret := by
  have hinfo := uniformAllChainTrajectories_support_info secret allChains
    trajectories allChains_nodup htrajectories
  funext leafIndex chain
  have hchain := hinfo chain (mem_allChains chain)
  exact chainValueTableOfList_zero_eq_of_forall₂ secret chain
    (trajectories chain) hchain.1 hchain.2 leafIndex

def allChainTrajectoryDrawTape
    (trajectories : AllChainTrajectories) :
    List ChainIndex → List Digest
  | [] => []
  | chain :: chains =>
      fixedChainTrajectoryDrawTape (trajectories chain) ++
        allChainTrajectoryDrawTape trajectories chains

@[simp]
theorem allChainTrajectoryDrawTape_nil
    (trajectories : AllChainTrajectories) :
    allChainTrajectoryDrawTape trajectories [] = [] := rfl

theorem allChainTrajectoryDrawTape_update_of_not_mem
    (trajectories : AllChainTrajectories) (chain : ChainIndex)
    (values : List FullChainTrajectory) : ∀ chains : List ChainIndex,
    chain ∉ chains →
    allChainTrajectoryDrawTape (Function.update trajectories chain values)
        chains =
      allChainTrajectoryDrawTape trajectories chains := by
  intro chains
  induction chains with
  | nil => simp
  | cons current chains ih =>
      intro hnotMem
      have hne : current ≠ chain := by
        intro heq
        subst current
        exact hnotMem (by simp)
      have htail : chain ∉ chains := by
        intro hmem
        exact hnotMem (by simp [hmem])
      simp [allChainTrajectoryDrawTape, Function.update_of_ne hne, ih htail]

theorem allChainTrajectoryDrawTape_update_cons
    (trajectories : AllChainTrajectories) (chain : ChainIndex)
    (values : List FullChainTrajectory) (chains : List ChainIndex)
    (hnotMem : chain ∉ chains) :
    allChainTrajectoryDrawTape
        (Function.update trajectories chain values) (chain :: chains) =
      fixedChainTrajectoryDrawTape values ++
        allChainTrajectoryDrawTape trajectories chains := by
  simp [allChainTrajectoryDrawTape,
    allChainTrajectoryDrawTape_update_of_not_mem trajectories chain values
      chains hnotMem]

theorem evalDistEq_uniformAllChainTrajectories_drawTape
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ chains : List ChainIndex, chains.Nodup →
    (fun trajectories =>
      allChainTrajectoryDrawTape trajectories chains) <$>
        uniformAllChainTrajectories secret chains =ᵈ
      OracleComp.drawList ($ᵗ Digest)
        (chains.length * (allLeafIndices.length * (chainLength - 1))) := by
  intro chains
  induction chains with
  | nil =>
      intro _hnodup
      simp [OracleComp.drawList]
  | cons chain chains ih =>
      intro hnodup
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [uniformAllChainTrajectories_cons]
      simp only [map_bind, bind_pure_comp]
      let blockSize := allLeafIndices.length * (chainLength - 1)
      calc
        _ = (uniformFixedChainTrajectories secret chain
              (chainLength - 1) allLeafIndices >>= fun first =>
            uniformAllChainTrajectories secret chains >>= fun rest =>
            pure (fixedChainTrajectoryDrawTape first ++
              allChainTrajectoryDrawTape rest chains)) := by
          refine _root_.bind_congr fun first => ?_
          calc
            _ = (fun rest => allChainTrajectoryDrawTape
                  (Function.update rest chain first) (chain :: chains)) <$>
                uniformAllChainTrajectories secret chains := by
              rw [Functor.map_map]
            _ = (fun rest => fixedChainTrajectoryDrawTape first ++
                  allChainTrajectoryDrawTape rest chains) <$>
                uniformAllChainTrajectories secret chains := by
              congr 1
              funext rest
              exact allChainTrajectoryDrawTape_update_cons rest chain first
                chains hnotMem
            _ = _ := by
              simp [map_eq_bind_pure_comp]
        _ = ((fixedChainTrajectoryDrawTape <$>
              uniformFixedChainTrajectories secret chain
                (chainLength - 1) allLeafIndices) >>= fun first =>
            ((fun rest => allChainTrajectoryDrawTape rest chains) <$>
              uniformAllChainTrajectories secret chains) >>= fun rest =>
            pure (first ++ rest)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (OracleComp.drawList ($ᵗ Digest) blockSize >>=
            fun first =>
            OracleComp.drawList ($ᵗ Digest)
              (chains.length * blockSize) >>= fun rest =>
            pure (first ++ rest)) :=
          (evalDistEq_uniformFixedChainTrajectories_drawTape secret chain
              (chainLength - 1) allLeafIndices).bind
            fun _ => (ih htailNodup).bind_left _
        _ = OracleComp.drawList ($ᵗ Digest)
              (blockSize + chains.length * blockSize) := by
          rw [drawList_append]
        _ = OracleComp.drawList ($ᵗ Digest)
              ((chain :: chains).length *
                (allLeafIndices.length * (chainLength - 1))) := by
          congr 1
          dsimp only [blockSize]
          simp [Nat.add_mul, Nat.add_comm]

noncomputable def globalTrajectoryEdgeTableTapeEquiv :
    (GlobalChainEdgeIndex → Digest) ≃
      (Fin globalTrajectoryEdgeOrder.length → Digest) :=
  (Equiv.piCongrLeft (fun _ : GlobalChainEdgeIndex => Digest)
    (globalTrajectoryEdgeOrder_nodup.getEquivOfForallMemList
      globalTrajectoryEdgeOrder mem_globalTrajectoryEdgeOrder)).symm

theorem listOfFn_globalTrajectoryEdgeTableTapeEquiv
    (table : GlobalChainEdgeIndex → Digest) :
    List.ofFn (globalTrajectoryEdgeTableTapeEquiv table) =
      globalTrajectoryEdgeOrder.map table := by
  rw [← List.ofFn_get (globalTrajectoryEdgeOrder.map table)]
  apply List.ext_get
  · simp
  · intro index hleft hright
    simp [globalTrajectoryEdgeTableTapeEquiv]

noncomputable def globalTrajectoryEdgeTableOfTape
    (targets : List Digest) : GlobalChainEdgeIndex → Digest :=
  if hlength : targets.length = globalTrajectoryEdgeOrder.length then
    globalTrajectoryEdgeTableTapeEquiv.symm fun index =>
      targets.get (Fin.cast hlength.symm index)
  else
    fun _ => 0

@[simp]
theorem globalTrajectoryEdgeTableOfTape_map
    (table : GlobalChainEdgeIndex → Digest) :
    globalTrajectoryEdgeTableOfTape
      (globalTrajectoryEdgeOrder.map table) = table := by
  unfold globalTrajectoryEdgeTableOfTape
  split
  · rename_i hlength
    apply globalTrajectoryEdgeTableTapeEquiv.injective
    rw [globalTrajectoryEdgeTableTapeEquiv.apply_symm_apply]
    funext index
    simp [globalTrajectoryEdgeTableTapeEquiv]
  · rename_i hlength
    exact (hlength (by simp)).elim

theorem evalDistEq_uniformGlobalTrajectoryEdgeTableTape_drawList :
    (fun table : GlobalChainEdgeIndex → Digest =>
      globalTrajectoryEdgeOrder.map table) <$>
        ($ᵗ (GlobalChainEdgeIndex → Digest)) =ᵈ
      OracleComp.drawList ($ᵗ Digest) globalTrajectoryEdgeOrder.length := by
  calc
    _ = List.ofFn <$>
        (globalTrajectoryEdgeTableTapeEquiv <$>
          ($ᵗ (GlobalChainEdgeIndex → Digest))) := by
      simp only [Functor.map_map]
      congr 1
      funext table
      exact (listOfFn_globalTrajectoryEdgeTableTapeEquiv table).symm
    _ =ᵈ List.ofFn <$>
        ($ᵗ (Fin globalTrajectoryEdgeOrder.length → Digest)) :=
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        globalTrajectoryEdgeTableTapeEquiv.bijective).map _
    _ =ᵈ OracleComp.drawList ($ᵗ Digest) globalTrajectoryEdgeOrder.length :=
      evalDistEq_listOfFn_uniform_drawList globalTrajectoryEdgeOrder.length

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1000000 in
theorem evalDistEq_globalTrajectoryEdgeTableOfTape_drawList_uniform :
    globalTrajectoryEdgeTableOfTape <$>
        OracleComp.drawList ($ᵗ Digest) globalTrajectoryEdgeOrder.length =ᵈ
      ($ᵗ (GlobalChainEdgeIndex → Digest)) := by
  calc
    _ =ᵈ globalTrajectoryEdgeTableOfTape <$>
        ((fun table : GlobalChainEdgeIndex → Digest =>
          globalTrajectoryEdgeOrder.map table) <$>
            ($ᵗ (GlobalChainEdgeIndex → Digest))) :=
      evalDistEq_uniformGlobalTrajectoryEdgeTableTape_drawList.symm.map _
    _ = ($ᵗ (GlobalChainEdgeIndex → Digest)) := by
      simp [Functor.map_map]

noncomputable def globalChainEdgeTableOfTrajectories
    (trajectories : AllChainTrajectories) :
    GlobalChainEdgeIndex → Digest := fun edge =>
  chainValueTableOfList (trajectories edge.1)
    (edge.2.1, chainStepNextDigit edge.2.2)

omit [Code] in
theorem fixedChainTrajectoryDrawTape_eq_edgeMap
    (trajectories : List FullChainTrajectory)
    (hlength : trajectories.length = lifetime) :
    fixedChainTrajectoryDrawTape trajectories =
      (allLeafIndices ×ˢ trajectoryChainSteps).map fun edge =>
        chainValueTableOfList trajectories
          (edge.1, chainStepNextDigit edge.2) := by
  let table := chainValueTableOfList trajectories
  have hinverse : listOfChainValueTable table = trajectories :=
    listOfChainValueTable_chainValueTableOfList trajectories hlength
  conv_lhs => rw [← hinverse]
  change List.flatMap trajectoryDrawTape (allLeafIndices.map fun leafIndex =>
      FullChainTrajectory.ofDigitTable fun digit => table (leafIndex, digit)) =
    (allLeafIndices ×ˢ trajectoryChainSteps).map fun edge =>
      table (edge.1, chainStepNextDigit edge.2)
  have hgeneral : ∀ leafIndices : List LeafIndex,
      List.flatMap trajectoryDrawTape (leafIndices.map fun leafIndex =>
        FullChainTrajectory.ofDigitTable fun digit => table (leafIndex, digit)) =
      (leafIndices ×ˢ trajectoryChainSteps).map fun edge =>
        table (edge.1, chainStepNextDigit edge.2) := by
    intro leafIndices
    induction leafIndices with
    | nil => simp
    | cons leafIndex leafIndices ih =>
        rw [List.map_cons, List.flatMap_cons, List.product_cons,
          List.map_append, ih]
        rw [trajectoryDrawTape_ofDigitTable]
        simp
  exact hgeneral allLeafIndices

theorem allChainTrajectoryDrawTape_eq_edgeMap
    (trajectories : AllChainTrajectories) :
    ∀ chains : List ChainIndex,
      (∀ chain ∈ chains, (trajectories chain).length = lifetime) →
      allChainTrajectoryDrawTape trajectories chains =
        (chains ×ˢ (allLeafIndices ×ˢ trajectoryChainSteps)).map
          (globalChainEdgeTableOfTrajectories trajectories) := by
  intro chains
  induction chains with
  | nil => simp
  | cons chain chains ih =>
      intro hlength
      have hhead := hlength chain (by simp)
      have htail : ∀ selected ∈ chains,
          (trajectories selected).length = lifetime := by
        intro selected hselected
        exact hlength selected (by simp [hselected])
      rw [allChainTrajectoryDrawTape, List.product_cons, List.map_append, ih htail]
      rw [fixedChainTrajectoryDrawTape_eq_edgeMap (trajectories chain) hhead]
      simp [globalChainEdgeTableOfTrajectories]

theorem globalTrajectoryEdgeTableOfTape_drawTape
    (trajectories : AllChainTrajectories)
    (hlength : ∀ chain, (trajectories chain).length = lifetime) :
    globalTrajectoryEdgeTableOfTape
        (allChainTrajectoryDrawTape trajectories allChains) =
      globalChainEdgeTableOfTrajectories trajectories := by
  rw [allChainTrajectoryDrawTape_eq_edgeMap trajectories allChains
    (fun chain _hchain => hlength chain)]
  exact globalTrajectoryEdgeTableOfTape_map
    (globalChainEdgeTableOfTrajectories trajectories)

set_option maxRecDepth 100000 in
theorem evalDistEq_uniformAllChainTrajectories_edgeTable_uniform
    (secret : LeafIndex → ChainIndex → Digest) :
    globalChainEdgeTableOfTrajectories <$>
        uniformAllChainTrajectories secret allChains =ᵈ
      ($ᵗ (GlobalChainEdgeIndex → Digest)) := by
  calc
    _ =ᵈ globalTrajectoryEdgeTableOfTape <$>
          ((fun trajectories =>
            allChainTrajectoryDrawTape trajectories allChains) <$>
              uniformAllChainTrajectories secret allChains) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]
      refine EvalDistEq.bind_congr_of_support _ fun trajectories htrajectories => ?_
      have hinfo := uniformAllChainTrajectories_support_info secret allChains
        trajectories allChains_nodup htrajectories
      simp only [pure_bind, Function.comp_apply]
      rw [globalTrajectoryEdgeTableOfTape_drawTape trajectories
        (fun chain => (hinfo chain (mem_allChains chain)).1)]
    _ =ᵈ globalTrajectoryEdgeTableOfTape <$>
          OracleComp.drawList ($ᵗ Digest)
            (allChains.length *
              (allLeafIndices.length * (chainLength - 1))) :=
      (evalDistEq_uniformAllChainTrajectories_drawTape secret allChains
        allChains_nodup).map _
    _ = globalTrajectoryEdgeTableOfTape <$>
          OracleComp.drawList ($ᵗ Digest)
            globalTrajectoryEdgeOrder.length := by
      rw [globalTrajectoryEdgeOrder_length]
    _ =ᵈ ($ᵗ (GlobalChainEdgeIndex → Digest)) :=
      evalDistEq_globalTrajectoryEdgeTableOfTape_drawList_uniform

theorem globalChainTableMaterialEquiv_trajectories
    (secret : LeafIndex → ChainIndex → Digest)
    (trajectories : AllChainTrajectories)
    (htrajectories : trajectories ∈ support
      (uniformAllChainTrajectories secret allChains)) :
    globalChainTableMaterialEquiv
        (globalChainValueTableOfTrajectories trajectories) =
      (secret, globalChainEdgeTableOfTrajectories trajectories) := by
  apply Prod.ext
  · exact uniformAllChainTrajectories_support_seeds secret trajectories
      htrajectories
  · rfl

noncomputable def uniformGlobalChainTableFromTrajectories :
    ProbComp (GlobalChainValueIndex → Digest) := do
  let secret ← Keygen.sampleSecret
  let trajectories ← uniformAllChainTrajectories secret allChains
  pure (globalChainValueTableOfTrajectories trajectories)

noncomputable def sampleSecretGlobalChainMaterial :
    ProbComp ((LeafIndex → ChainIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest)) :=
  Prod.mk <$> Keygen.sampleSecret <*>
    ($ᵗ (GlobalChainEdgeIndex → Digest))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000000 in
theorem evalDistEq_sampleSecretGlobalChainMaterial_independent :
    sampleSecretGlobalChainMaterial =ᵈ independentGlobalChainTableMaterial := by
  unfold sampleSecretGlobalChainMaterial independentGlobalChainTableMaterial
    Keygen.sampleSecret
  exact EvalDistEq.rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000000 in
theorem evalDistEq_uniformGlobalChainTableFromTrajectories_uniform :
    uniformGlobalChainTableFromTrajectories =ᵈ
      ($ᵗ (GlobalChainValueIndex → Digest)) := by
  unfold uniformGlobalChainTableFromTrajectories
  calc
    _ =ᵈ (Keygen.sampleSecret >>= fun secret =>
          uniformAllChainTrajectories secret allChains >>= fun trajectories =>
          pure (globalChainTableMaterialEquiv.symm
            (secret, globalChainEdgeTableOfTrajectories trajectories))) := by
      refine EvalDistEq.bind_right _ fun secret => ?_
      refine EvalDistEq.bind_congr_of_support _ fun trajectories htrajectories => ?_
      rw [← globalChainTableMaterialEquiv_trajectories secret trajectories
        htrajectories, globalChainTableMaterialEquiv.symm_apply_apply]
    _ = (Keygen.sampleSecret >>= fun secret =>
          (globalChainEdgeTableOfTrajectories <$>
            uniformAllChainTrajectories secret allChains) >>= fun edges =>
          pure (globalChainTableMaterialEquiv.symm (secret, edges))) := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ (Keygen.sampleSecret >>= fun secret =>
          ($ᵗ (GlobalChainEdgeIndex → Digest)) >>= fun edges =>
          pure (globalChainTableMaterialEquiv.symm (secret, edges))) :=
      EvalDistEq.bind_right _ fun secret =>
        (evalDistEq_uniformAllChainTrajectories_edgeTable_uniform secret).bind_left _
    _ = globalChainTableMaterialEquiv.symm <$>
          sampleSecretGlobalChainMaterial := by
      simp [sampleSecretGlobalChainMaterial, monad_norm]
    _ =ᵈ globalChainTableMaterialEquiv.symm <$>
          independentGlobalChainTableMaterial :=
      evalDistEq_sampleSecretGlobalChainMaterial_independent.map _
    _ =ᵈ ($ᵗ (GlobalChainValueIndex → Digest)) := by
      have h := evalDistEq_split_uniformGlobalChainTable_independent.map
        globalChainTableMaterialEquiv.symm
      simpa [Functor.map_map] using h.symm

set_option maxRecDepth 100000 in
theorem evalDistEq_programmedAllChainTrajectories_fst_uniform
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec),
      Prod.fst <$>
          programmedAllChainTrajectoriesFromCache parameter secret cache chains =ᵈ
        uniformAllChainTrajectories secret chains := by
  intro chains
  induction chains with
  | nil =>
      intro cache
      simp
  | cons chain chains ih =>
      intro cache
      rw [programmedAllChainTrajectoriesFromCache_cons,
        uniformAllChainTrajectories_cons]
      simp only [map_bind, bind_pure_comp]
      let firstProgram := programmedFixedSeedChainTrajectoriesFromCache
        parameter secret chain (chainLength - 1) cache allLeafIndices
      calc
        _ =ᵈ (firstProgram >>= fun first =>
              uniformAllChainTrajectories secret chains >>= fun rest =>
              pure (Function.update rest chain first.1)) := by
          refine EvalDistEq.bind_right _ fun first => ?_
          calc
            _ = (fun rest => Function.update rest chain first.1) <$>
                  (Prod.fst <$>
                    programmedAllChainTrajectoriesFromCache parameter secret
                      first.2 chains) := by
              simp [map_eq_bind_pure_comp, bind_assoc]
            _ =ᵈ (fun rest => Function.update rest chain first.1) <$>
                  uniformAllChainTrajectories secret chains :=
              (ih first.2).map _
            _ = _ := by
              simp [map_eq_bind_pure_comp]
        _ = ((Prod.fst <$> firstProgram) >>= fun first =>
              uniformAllChainTrajectories secret chains >>= fun rest =>
              pure (Function.update rest chain first)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (uniformFixedChainTrajectories secret chain
              (chainLength - 1) allLeafIndices >>= fun first =>
              uniformAllChainTrajectories secret chains >>= fun rest =>
              pure (Function.update rest chain first)) :=
          (evalDistEq_programmedFixedChainTrajectories_fst_uniform parameter
            secret chain (chainLength - 1) le_rfl allLeafIndices cache).bind_left _
        _ = _ := by simp [map_eq_bind_pure_comp]

theorem evalDistEq_rootTree_run_allChainTrajectories_then_rootTree
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chains : List ChainIndex) (initialCache : QueryCache HashSpec) :
    (simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run initialCache =ᵈ
      (Wots.allChainTrajectoriesFromCache parameter secret
        initialCache chains >>= fun trajectoryResult =>
          (simulateQ randomOracle
            (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
              OracleComp HashSpec Digest)).run trajectoryResult.2) := by
  induction chains generalizing initialCache with
  | nil => simp
  | cons chain chains ih =>
      calc
        (simulateQ randomOracle
            (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
              OracleComp HashSpec Digest)).run initialCache =ᵈ
          (Wots.fixedSeedChainTrajectoriesFromCache parameter secret
            chain (chainLength - 1) initialCache allLeafIndices >>=
              fun first =>
            (simulateQ randomOracle
              (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                OracleComp HashSpec Digest)).run first.2) :=
          evalDistEq_rootTree_run_fixedSeedTrajectories_then_rootTree
            parameter secret chain (chainLength - 1) le_rfl allLeafIndices
              initialCache
        _ =ᵈ (Wots.fixedSeedChainTrajectoriesFromCache parameter
              secret chain (chainLength - 1) initialCache allLeafIndices >>=
            fun first =>
            Wots.allChainTrajectoriesFromCache parameter secret first.2
              chains >>= fun rest =>
            (simulateQ randomOracle
              (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                OracleComp HashSpec Digest)).run rest.2) :=
          EvalDistEq.bind_right _ fun first => ih first.2
        _ = (Wots.allChainTrajectoriesFromCache parameter secret
              initialCache (chain :: chains) >>= fun trajectoryResult =>
            (simulateQ randomOracle
              (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                OracleComp HashSpec Digest)).run trajectoryResult.2) := by
          rw [Wots.allChainTrajectoriesFromCache_cons]
          simp only [bind_assoc, pure_bind]

noncomputable def allChainTrajectoryKeygen :
    ProbComp (ProgrammedGlobalChainKeygenView × AllChainTrajectories) := do
  let parameter ← Keygen.samplePublicParameter
  let secret ← Keygen.sampleSecret
  let trajectoryResult ← Wots.allChainTrajectoriesFromCache parameter
    secret ∅ allChains
  let rootResult ← (simulateQ randomOracle
    (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
      OracleComp HashSpec Digest)).run trajectoryResult.2
  let secretKey : SecretKey := (SecretKey.withoutPrecomputation parameter secret)
  pure ({
    publicKey := ⟨rootResult.1, parameter⟩
    secretKey
    cache := rootResult.2
    table := globalKeygenChainValueTable rootResult.2 secretKey
  }, trajectoryResult.1)

noncomputable def programmedAllChainTrajectoryKeygen :
    ProbComp (ProgrammedGlobalChainKeygenView × AllChainTrajectories) := do
  let parameter ← Keygen.samplePublicParameter
  let secret ← Keygen.sampleSecret
  let trajectoryResult ← programmedAllChainTrajectoriesFromCache parameter
    secret ∅ allChains
  let rootResult ← (simulateQ randomOracle
    (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
      OracleComp HashSpec Digest)).run trajectoryResult.2
  let secretKey : SecretKey := (SecretKey.withoutPrecomputation parameter secret)
  pure ({
    publicKey := ⟨rootResult.1, parameter⟩
    secretKey
    cache := rootResult.2
    table := globalKeygenChainValueTable rootResult.2 secretKey
  }, trajectoryResult.1)

theorem evalDistEq_allChainTrajectoryKeygen_programmed :
    allChainTrajectoryKeygen =ᵈ programmedAllChainTrajectoryKeygen := by
  unfold allChainTrajectoryKeygen programmedAllChainTrajectoryKeygen
  refine EvalDistEq.bind_right _ fun parameter => ?_
  refine EvalDistEq.bind_right _ fun secret => ?_
  exact (evalDistEq_allChainTrajectories_programmed parameter secret allChains ∅
    allChains_nodup (by simp [AllChainAddressesAbsent])).bind_left _

def eraseAllChainTrajectories
    (result : ProgrammedGlobalChainKeygenView × AllChainTrajectories) :
    ProgrammedGlobalChainKeygenView := result.1

theorem evalDistEq_explicitGlobalChainKeygen_allChainTrajectoryKeygen :
    explicitGlobalChainKeygen =ᵈ
      eraseAllChainTrajectories <$> allChainTrajectoryKeygen := by
  unfold explicitGlobalChainKeygen allChainTrajectoryKeygen
    eraseAllChainTrajectories
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  refine EvalDistEq.bind_right _ fun parameter => ?_
  refine EvalDistEq.bind_right _ fun secret => ?_
  refine ((evalDistEq_rootTree_run_allChainTrajectories_then_rootTree parameter
    secret allChains ∅).map _).trans ?_
  rw [map_bind]

theorem evalDistEq_actualGlobalChainKeygen_allChainTrajectoryKeygen :
    actualGlobalChainKeygen =ᵈ
      eraseAllChainTrajectories <$> allChainTrajectoryKeygen :=
  evalDistEq_actualGlobalChainKeygen_explicit.trans
    evalDistEq_explicitGlobalChainKeygen_allChainTrajectoryKeygen

theorem evalDistEq_actualGlobalChainKeygen_programmedAllChainTrajectories :
    actualGlobalChainKeygen =ᵈ
      eraseAllChainTrajectories <$> programmedAllChainTrajectoryKeygen :=
  evalDistEq_actualGlobalChainKeygen_allChainTrajectoryKeygen.trans
    (evalDistEq_allChainTrajectoryKeygen_programmed.map _)

theorem Wots.fixedSeedChainTrajectoriesFromCache_avoids_leaf
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (targetLeafIndex : LeafIndex)
    (input : HashInput)
    (hinput : AtHashAddress parameter (.leaf targetLeafIndex) input) :
    ∀ (leafIndices : List LeafIndex) (cache : QueryCache HashSpec)
      (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec),
      cache input = none →
      result ∈ support
        (Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
          steps cache leafIndices) →
      result.2 input = none := by
  intro leafIndices
  induction leafIndices with
  | nil =>
      intro cache result hcache hresult
      simp only [Wots.fixedSeedChainTrajectoriesFromCache_nil,
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact hcache
  | cons leafIndex leafIndices ih =>
      intro cache result hcache hresult
      rw [Wots.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      apply ih first.2 rest
      · apply CacheReplay.cache_none_of_zero_query_bound
          (Wots.chainTrajectory parameter leafIndex chain 0 steps
            (secret leafIndex chain)) input cache first.2 first.1
        · apply OracleComp.IsQueryBoundP.of_imp
            (p' := AtHashAddress parameter (.leaf targetLeafIndex))
          · intro candidate heq
            subst candidate
            exact hinput
          · apply Wots.chainTrajectory_queryBound_zero_of_avoids
            intro offset hoffset hvalid heq
            simp at heq
        · exact hcache
        · exact hfirst
      · exact hrest

theorem Wots.fixedSeedChainTrajectoriesFromCache_avoids_merkle
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (level : MerkleLevel)
    (node : MerkleNode) (input : HashInput)
    (hinput : AtHashAddress parameter (.merkle level node) input) :
    ∀ (leafIndices : List LeafIndex) (cache : QueryCache HashSpec)
      (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec),
      cache input = none →
      result ∈ support
        (Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
          steps cache leafIndices) →
      result.2 input = none := by
  intro leafIndices
  induction leafIndices with
  | nil =>
      intro cache result hcache hresult
      simp only [Wots.fixedSeedChainTrajectoriesFromCache_nil,
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact hcache
  | cons leafIndex leafIndices ih =>
      intro cache result hcache hresult
      rw [Wots.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      apply ih first.2 rest
      · apply CacheReplay.cache_none_of_zero_query_bound
          (Wots.chainTrajectory parameter leafIndex chain 0 steps
            (secret leafIndex chain)) input cache first.2 first.1
        · apply OracleComp.IsQueryBoundP.of_imp
            (p' := AtHashAddress parameter (.merkle level node))
          · intro candidate heq
            subst candidate
            exact hinput
          · apply Wots.chainTrajectory_queryBound_zero_of_avoids
            intro offset hoffset hvalid heq
            simp at heq
        · exact hcache
        · exact hfirst
      · exact hrest

theorem Wots.allChainTrajectoriesFromCache_avoids_leaf
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLeafIndex : LeafIndex) (input : HashInput)
    (hinput : AtHashAddress parameter (.leaf targetLeafIndex) input) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec)
      (result : AllChainTrajectories × QueryCache HashSpec),
      cache input = none →
      result ∈ support
        (Wots.allChainTrajectoriesFromCache parameter secret cache chains) →
      result.2 input = none := by
  intro chains
  induction chains with
  | nil =>
      intro cache result hcache hresult
      simp only [Wots.allChainTrajectoriesFromCache_nil, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact hcache
  | cons chain chains ih =>
      intro cache result hcache hresult
      rw [Wots.allChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      apply ih first.2 rest
      · exact Wots.fixedSeedChainTrajectoriesFromCache_avoids_leaf
          parameter secret chain (chainLength - 1) targetLeafIndex input hinput
            allLeafIndices cache first hcache hfirst
      · exact hrest

theorem Wots.allChainTrajectoriesFromCache_avoids_merkle
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (level : MerkleLevel) (node : MerkleNode) (input : HashInput)
    (hinput : AtHashAddress parameter (.merkle level node) input) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec)
      (result : AllChainTrajectories × QueryCache HashSpec),
      cache input = none →
      result ∈ support
        (Wots.allChainTrajectoriesFromCache parameter secret cache chains) →
      result.2 input = none := by
  intro chains
  induction chains with
  | nil =>
      intro cache result hcache hresult
      simp only [Wots.allChainTrajectoriesFromCache_nil, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact hcache
  | cons chain chains ih =>
      intro cache result hcache hresult
      rw [Wots.allChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      apply ih first.2 rest
      · exact Wots.fixedSeedChainTrajectoriesFromCache_avoids_merkle
          parameter secret chain (chainLength - 1) level node input hinput
            allLeafIndices cache first hcache hfirst
      · exact hrest

theorem programmedAllChainTrajectories_treeValuesFresh
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (result : AllChainTrajectories × QueryCache HashSpec)
    (hresult : result ∈ support
      (programmedAllChainTrajectoriesFromCache parameter secret ∅
        allChains)) :
    TreeValuesFresh parameter allTreeValueIndices result.2 := by
  have hactual : result ∈ support
      (Wots.allChainTrajectoriesFromCache parameter secret ∅
        allChains) := by
    rw [OracleComp.support_eq_of_evalDistEq
      (evalDistEq_allChainTrajectories_programmed parameter secret allChains ∅
        allChains_nodup (by simp [AllChainAddressesAbsent]))]
    exact hresult
  intro index _hindex input hinput
  by_cases hzero : index.1.val = 0
  · unfold TreeValueIndex.domain at hinput
    rw [dite_eq_left hzero] at hinput
    exact Wots.allChainTrajectoriesFromCache_avoids_leaf parameter secret
      index.node input hinput allChains ∅ result (by simp) hactual
  · unfold TreeValueIndex.domain at hinput
    rw [dite_eq_right hzero] at hinput
    exact Wots.allChainTrajectoriesFromCache_avoids_merkle parameter secret
      ⟨index.1.val - 1, by omega⟩ index.node input hinput allChains ∅
        result (by simp) hactual

abbrev GlobalChainTrajectoryMaterial :=
  (LeafIndex → ChainIndex → Digest) ×
    (AllChainTrajectories × QueryCache HashSpec)

noncomputable def globalChainTrajectoryMaterialTable
    (material : GlobalChainTrajectoryMaterial) :
    GlobalChainValueIndex → Digest :=
  globalChainValueTableOfTrajectories material.2.1

noncomputable def programmedGlobalChainTrajectoryMaterial
    (parameter : PublicParameter) : ProbComp GlobalChainTrajectoryMaterial := do
  let secret ← Keygen.sampleSecret
  let trajectories ← programmedAllChainTrajectoriesFromCache parameter
    secret ∅ allChains
  pure (secret, trajectories)

noncomputable def programmedGlobalChainTrajectoryMaterialWithBase
    (parameter : PublicParameter) :
    ProbComp (GlobalChainTrajectoryMaterial ×
      (GlobalChainValueIndex → Digest)) := do
  let base ← $ᵗ (GlobalChainValueIndex → Digest)
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  pure (material, base)

theorem programmedGlobalChainTrajectoryMaterial_support_trajectories
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter)) :
    material.2 ∈ support
      (programmedAllChainTrajectoriesFromCache parameter material.1 ∅
        allChains) := by
  unfold programmedGlobalChainTrajectoryMaterial at hmaterial
  rw [mem_support_bind_iff] at hmaterial
  obtain ⟨secret, _hsecret, htrajectories⟩ := hmaterial
  rw [mem_support_bind_iff] at htrajectories
  obtain ⟨trajectories, htrajectories, hpure⟩ := htrajectories
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst material
  exact htrajectories

theorem evalDistEq_programmedGlobalChainTrajectoryMaterial_table_uniform
    (parameter : PublicParameter) :
    globalChainTrajectoryMaterialTable <$>
        programmedGlobalChainTrajectoryMaterial parameter =ᵈ
      ($ᵗ (GlobalChainValueIndex → Digest)) := by
  unfold programmedGlobalChainTrajectoryMaterial
    globalChainTrajectoryMaterialTable
  simp only [map_eq_bind_pure_comp, bind_assoc]
  calc
    _ = (Keygen.sampleSecret >>= fun secret =>
          globalChainValueTableOfTrajectories <$>
            (Prod.fst <$> programmedAllChainTrajectoriesFromCache parameter
              secret ∅ allChains)) := by
      refine _root_.bind_congr fun secret => ?_
      simp [map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ (Keygen.sampleSecret >>= fun secret =>
          globalChainValueTableOfTrajectories <$>
            uniformAllChainTrajectories secret allChains) :=
      EvalDistEq.bind_right _ fun secret =>
        (evalDistEq_programmedAllChainTrajectories_fst_uniform parameter
          secret allChains ∅).map _
    _ = uniformGlobalChainTableFromTrajectories := by
      simp only [uniformGlobalChainTableFromTrajectories, map_eq_bind_pure_comp,
        Function.comp_def]
    _ =ᵈ ($ᵗ (GlobalChainValueIndex → Digest)) :=
      evalDistEq_uniformGlobalChainTableFromTrajectories_uniform

def globalChainTrajectoryMaterialBase
    (result : GlobalChainTrajectoryMaterial ×
      (GlobalChainValueIndex → Digest)) :
    GlobalChainValueIndex → Digest := result.2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
set_option linter.constructorNameAsVariable false in
theorem evalDistEq_programmedGlobalChainTrajectoryMaterial_table_base
    (parameter : PublicParameter) :
    globalChainTrajectoryMaterialTable <$>
        programmedGlobalChainTrajectoryMaterial parameter =ᵈ
      globalChainTrajectoryMaterialBase <$>
        programmedGlobalChainTrajectoryMaterialWithBase parameter := by
  calc
    _ =ᵈ ($ᵗ (GlobalChainValueIndex → Digest)) :=
      evalDistEq_programmedGlobalChainTrajectoryMaterial_table_uniform
        parameter
    _ =ᵈ globalChainTrajectoryMaterialBase <$>
        programmedGlobalChainTrajectoryMaterialWithBase parameter := by
      unfold programmedGlobalChainTrajectoryMaterialWithBase
        globalChainTrajectoryMaterialBase
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]
      symm
      calc
        _ =ᵈ ($ᵗ (GlobalChainValueIndex → Digest) >>= fun base =>
              pure base) :=
          EvalDistEq.bind_right _ fun base =>
            OracleComp.EvalDistEq.bind_const
              (programmedGlobalChainTrajectoryMaterial parameter) (pure base)
        _ = _ := by simp

structure CoupledGlobalChainKeygenView where
  secret : LeafIndex → ChainIndex → Digest
  table : GlobalChainValueIndex → Digest
  values : List Digest
  cache : QueryCache HashSpec

def CoupledGlobalChainKeygenView.root
    (parameter : PublicParameter) (view : CoupledGlobalChainKeygenView) :
    Digest :=
  CacheReplay.treeNode view.cache parameter view.secret
    treeHeight Merkle.rootNode

def CoupledGlobalChainKeygenView.authenticationPath
    (parameter : PublicParameter) (view : CoupledGlobalChainKeygenView)
    (leafIndex : LeafIndex) : MerkleLevel → Digest :=
  CacheReplay.authenticationPath view.cache
    (SecretKey.withoutPrecomputation parameter view.secret) leafIndex

noncomputable def coupledGlobalChainKeygenExperiment
    (parameter : PublicParameter) : ProbComp CoupledGlobalChainKeygenView := do
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  let tree ← treeValues parameter material.1 allTreeValueIndices
    material.2.2
  pure {
    secret := material.1
    table := globalChainTrajectoryMaterialTable material
    values := tree.1
    cache := tree.2
  }

def CoupledGlobalChainKeygenRelation
    (parameter : PublicParameter)
    (left : CoupledGlobalChainKeygenView)
    (right : CoupledGlobalChainKeygenView ×
      (GlobalChainValueIndex → Digest)) : Prop :=
  left.table = right.2 ∧
    left.root parameter = right.1.root parameter ∧
    (∀ leafIndex,
      left.authenticationPath parameter leafIndex =
        right.1.authenticationPath parameter leafIndex) ∧
    left.values = right.1.values ∧
    TreeValuesReplay parameter left.secret left.cache
      allTreeValueIndices left.values ∧
    TreeValuesReplay parameter right.1.secret right.1.cache
      allTreeValueIndices right.1.values

theorem programmedGlobalChainTrajectoryMaterial_table_eq_keygenTable
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter))
    (tree : List Digest × QueryCache HashSpec)
    (htree : tree ∈ support
      (treeValues parameter material.1 allTreeValueIndices material.2.2)) :
    globalChainTrajectoryMaterialTable material =
      globalKeygenChainValueTable tree.2
        (SecretKey.withoutPrecomputation parameter material.1) := by
  have hprogrammed :=
    programmedGlobalChainTrajectoryMaterial_support_trajectories parameter
      material hmaterial
  have hactual : material.2 ∈ support
      (Wots.allChainTrajectoriesFromCache parameter material.1 ∅
        allChains) := by
    rw [OracleComp.support_eq_of_evalDistEq
      (evalDistEq_allChainTrajectories_programmed parameter material.1
        allChains ∅ allChains_nodup (by simp [AllChainAddressesAbsent]))]
    exact hprogrammed
  exact Wots.allChainTrajectoriesFromCache_globalTable_eq parameter
    material.1 material.2 tree.2 hactual
      (treeValues_cache_le parameter material.1 allTreeValueIndices
        material.2.2 tree htree)

def CoupledGlobalChainKeygenView.toProgrammedView
    (parameter : PublicParameter) (view : CoupledGlobalChainKeygenView) :
    ProgrammedGlobalChainKeygenView := {
  publicKey := ⟨view.root parameter, parameter⟩
  secretKey := SecretKey.withoutPrecomputation parameter view.secret
  cache := view.cache
  table := view.table
}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem evalDistEq_coupledGlobalChainKeygen_toProgrammedView
    (parameter : PublicParameter) :
    CoupledGlobalChainKeygenView.toProgrammedView parameter <$>
      coupledGlobalChainKeygenExperiment parameter =ᵈ
    (programmedGlobalChainTrajectoryMaterial parameter >>=
      fun material =>
      (simulateQ randomOracle
        (Merkle.treeNode parameter material.1 treeHeight Merkle.rootNode :
          OracleComp HashSpec Digest)).run material.2.2 >>= fun rootResult =>
      pure ({
        publicKey := ⟨rootResult.1, parameter⟩
        secretKey := SecretKey.withoutPrecomputation parameter material.1
        cache := rootResult.2
        table := globalKeygenChainValueTable rootResult.2
          (SecretKey.withoutPrecomputation parameter material.1)
      } : ProgrammedGlobalChainKeygenView)) := by
  unfold coupledGlobalChainKeygenExperiment
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  refine EvalDistEq.bind_congr_of_support _ fun material hmaterial => ?_
  let finish : Digest × QueryCache HashSpec →
      ProbComp ProgrammedGlobalChainKeygenView := fun rootResult => pure {
    publicKey := ⟨rootResult.1, parameter⟩
    secretKey := SecretKey.withoutPrecomputation parameter material.1
    cache := rootResult.2
    table := globalKeygenChainValueTable rootResult.2
      (SecretKey.withoutPrecomputation parameter material.1)
  }
  symm
  calc
    (simulateQ randomOracle
          (Merkle.treeNode parameter material.1 treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest)).run material.2.2 >>= finish =ᵈ
      ((fun tree : List Digest × QueryCache HashSpec =>
          (CacheReplay.treeNode tree.2 parameter material.1
            treeHeight Merkle.rootNode, tree.2)) <$>
            treeValues parameter material.1 allTreeValueIndices
              material.2.2) >>= finish :=
      (evalDistEq_rootTree_run_treeValues_root_cache parameter material.1
        material.2.2).bind_left finish
    _ =ᵈ (treeValues parameter material.1 allTreeValueIndices
          material.2.2 >>= fun tree =>
        pure (CoupledGlobalChainKeygenView.toProgrammedView parameter {
          secret := material.1
          table := globalChainTrajectoryMaterialTable material
          values := tree.1
          cache := tree.2
        })) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      refine EvalDistEq.bind_congr_of_support _ fun tree htree => ?_
      unfold finish CoupledGlobalChainKeygenView.toProgrammedView
        CoupledGlobalChainKeygenView.root
      rw [programmedGlobalChainTrajectoryMaterial_table_eq_keygenTable
        parameter material hmaterial tree htree]

noncomputable def coupledGlobalChainKeygen :
    ProbComp ProgrammedGlobalChainKeygenView := do
  let parameter ← Keygen.samplePublicParameter
  let view ← coupledGlobalChainKeygenExperiment parameter
  pure (view.toProgrammedView parameter)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem evalDistEq_coupledGlobalChainKeygen_programmedTrajectories :
    coupledGlobalChainKeygen =ᵈ
      eraseAllChainTrajectories <$> programmedAllChainTrajectoryKeygen := by
  unfold coupledGlobalChainKeygen programmedAllChainTrajectoryKeygen
    eraseAllChainTrajectories
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  refine EvalDistEq.bind_right _ fun parameter => ?_
  calc
    _ = CoupledGlobalChainKeygenView.toProgrammedView parameter <$>
        coupledGlobalChainKeygenExperiment parameter := by
      simp only [map_eq_bind_pure_comp, Function.comp_def]
    _ =ᵈ _ := evalDistEq_coupledGlobalChainKeygen_toProgrammedView parameter
    _ = _ := by
      unfold programmedGlobalChainTrajectoryMaterial
      simp only [bind_assoc, pure_bind]

def ProgrammedGlobalChainKeygenRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : ProgrammedGlobalChainKeygenView ×
      (GlobalChainValueIndex → Digest)) : Prop :=
  left.table = right.2 ∧
    left.publicKey = right.1.publicKey ∧
    (∀ leafIndex,
      CacheReplay.authenticationPath left.cache left.secretKey leafIndex =
        CacheReplay.authenticationPath right.1.cache
          right.1.secretKey leafIndex)

def ProgrammedGlobalChainKeygenFullRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : ProgrammedGlobalChainKeygenView ×
      (GlobalChainValueIndex → Digest)) : Prop :=
  ProgrammedGlobalChainKeygenRelation left right ∧
    ∃ values,
      TreeValuesReplay left.secretKey.parameter left.secretKey.chainStart
        left.cache allTreeValueIndices values ∧
      TreeValuesReplay right.1.secretKey.parameter
        right.1.secretKey.chainStart right.1.cache allTreeValueIndices values

end Xmss.Generic.CappedExecution
