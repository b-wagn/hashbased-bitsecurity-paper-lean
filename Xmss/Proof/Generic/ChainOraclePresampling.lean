import Xmss.Proof.Generic.QueryPresence
import Xmss.Proof.Generic.StatementLemmas
import Xmss.Proof.Generic.ChainTableUniformity
import Xmss.Proof.Generic.AdaptiveFreshTarget
import Xmss.Proof.Common.RandomOraclePresampling
import Xmss.Proof.Generic.HiddenValue
import Xmss.Proof.Common.UniformFiniteTable

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic
open OracleComp.ProgramLogic.Relational

namespace Xmss.Generic.CacheReplay

variable [Code]

theorem chainWalk_query_cached_in_largerCache
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) (offset : Nat)
    (hoffset : offset < steps)
    (hposition : position + offset < chainLength - 1)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Wots.chainWalk parameter leafIndex chain position steps value :
          OracleComp HashSpec Digest)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output, largerCache
      (CacheView.chainInput parameter leafIndex chain
        ⟨position + offset, hposition⟩
        (Wots.walk (CacheView.chainStep largerCache parameter leafIndex chain)
          position offset value)) = some output := by
  induction steps generalizing offset initialCache resultCache digest with
  | zero => omega
  | succ steps ih =>
      rw [Wots.chainWalk, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨previous, middleCache⟩, hprefix, hrest⟩ := hmem
      have hmiddleLe : middleCache ≤ resultCache :=
        randomOracle_cache_le
          (if hlast : position + steps < chainLength - 1 then
            Hashing.chainHash parameter leafIndex chain ⟨position + steps, hlast⟩ previous
          else pure 0 : OracleComp HashSpec Digest)
          middleCache (digest, resultCache) hrest
      by_cases hbefore : offset < steps
      · exact ih offset hbefore hposition initialCache middleCache previous hprefix
          (hmiddleLe.trans hle)
      · have hoffsetEq : offset = steps := by omega
        subst offset
        simp only [hposition, ↓reduceDIte] at hrest
        obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached parameter
          (.chain leafIndex chain ⟨position + steps, hposition⟩)
          (Hashing.digestBytes previous) middleCache resultCache digest hrest
        have hprevious := eval_answerFn_largerCache_eq_of_mem_support
          (Wots.chainWalk parameter leafIndex chain position steps value :
            OracleComp HashSpec Digest)
          initialCache middleCache largerCache previous hprefix (hmiddleLe.trans hle)
        rw [eval_chainWalk] at hprevious
        refine ⟨output, ?_⟩
        rw [hprevious]
        exact hle hcached

omit [Code] in
theorem sequenceFin_component_support_in_largerCache {n : Nat}
    (computation : Fin n → OracleComp HashSpec α) (target : Fin n)
    (initialCache resultCache largerCache : QueryCache HashSpec) (values : Fin n → α)
    (hmem : (values, resultCache) ∈ support
      ((simulateQ randomOracle (sequenceFin computation)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ beforeCache afterCache value,
      (value, afterCache) ∈ support
        ((simulateQ randomOracle (computation target)).run beforeCache) ∧
      afterCache ≤ largerCache := by
  induction n generalizing initialCache resultCache largerCache with
  | zero => exact Fin.elim0 target
  | succ n ih =>
      rw [sequenceFin, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨head, headCache⟩, hhead, hrest⟩ := hmem
      obtain rfl | ⟨tailTarget, rfl⟩ := target.eq_zero_or_eq_succ
      · have hheadLe : headCache ≤ largerCache :=
          (randomOracle_cache_le
            (do
              let tail ← sequenceFin fun index : Fin n => computation index.succ
              pure (Fin.cases head tail) : OracleComp HashSpec (Fin (n + 1) → α))
            headCache (values, resultCache) hrest).trans hle
        exact ⟨initialCache, headCache, head, hhead, hheadLe⟩
      · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
        obtain ⟨⟨tail, tailCache⟩, htail, hfinal⟩ := hrest
        simp only [simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hfinal
        cases hfinal
        exact ih (fun index => computation index.succ) tailTarget headCache resultCache
          largerCache tail htail hle

theorem oneTimePublicKey_chain_query_cached_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (endpoints : ChainIndex → Digest)
    (hmem : (endpoints, resultCache) ∈ support
      ((simulateQ randomOracle
        (Wots.oneTimePublicKey parameter secret leafIndex :
          OracleComp HashSpec (ChainIndex → Digest))).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output, largerCache
      (CacheView.chainInput parameter leafIndex chain step
        (Wots.walk (CacheView.chainStep largerCache parameter leafIndex chain)
          0 step.val (secret leafIndex chain))) = some output := by
  unfold Wots.oneTimePublicKey at hmem
  obtain ⟨beforeCache, afterCache, value, hchain, hafterLe⟩ :=
    sequenceFin_component_support_in_largerCache
      (fun index => Wots.chainWalk parameter leafIndex index 0 (chainLength - 1)
        (secret leafIndex index) : ChainIndex → OracleComp HashSpec Digest)
      chain initialCache resultCache largerCache endpoints hmem hle
  obtain ⟨output, hcached⟩ := chainWalk_query_cached_in_largerCache parameter leafIndex
    chain 0 (chainLength - 1) (secret leafIndex chain) step.val step.isLt
    (by simpa only [zero_add] using step.isLt) beforeCache afterCache largerCache value
    hchain hafterLe
  have hstepEq : (⟨0 + step.val, by simpa only [zero_add] using step.isLt⟩ : ChainStep) =
      step := by
    apply Fin.ext
    simp
  rw [hstepEq] at hcached
  exact ⟨output, hcached⟩

theorem leafAt_chain_query_cached_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Merkle.leafAt parameter secret leafIndex : OracleComp HashSpec Digest)).run
          initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output, largerCache
      (CacheView.chainInput parameter leafIndex chain step
        (Wots.walk (CacheView.chainStep largerCache parameter leafIndex chain)
          0 step.val (secret leafIndex chain))) = some output := by
  unfold Merkle.leafAt at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨endpoints, middleCache⟩, honeTime, hleaf⟩ := hmem
  have hmiddleLe : middleCache ≤ resultCache :=
    randomOracle_cache_le (Hashing.leafHash parameter leafIndex endpoints :
      OracleComp HashSpec Digest) middleCache (digest, resultCache) hleaf
  exact oneTimePublicKey_chain_query_cached_in_largerCache parameter secret leafIndex chain
    step initialCache middleCache largerCache endpoints honeTime (hmiddleLe.trans hle)

theorem treeNode_chain_query_cached_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node)
    (hcover : TreeCovers levels node leafIndex)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Merkle.treeNode parameter secret levels node :
          OracleComp HashSpec Digest)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output, largerCache
      (CacheView.chainInput parameter leafIndex chain step
        (Wots.walk (CacheView.chainStep largerCache parameter leafIndex chain)
          0 step.val (secret leafIndex chain))) = some output := by
  induction levels generalizing node initialCache resultCache digest with
  | zero =>
      have hnode : node = leafIndex := treeCovers_zero_iff node leafIndex |>.mp hcover
      subst node
      rw [Merkle.treeNode_zero_eq] at hmem
      exact leafAt_chain_query_cached_in_largerCache parameter secret leafIndex chain step
        initialCache resultCache largerCache digest hmem hle
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      rw [Merkle.treeNode_succ_eq, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨left, leftCache⟩, hleft, hrest⟩ := hmem
      have hrestAll := hrest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
      obtain ⟨⟨right, rightCache⟩, hright, hnode⟩ := hrest
      have hpartition := treeCovers_children_sum levels node leafIndex hvalid
      rw [if_pos hcover] at hpartition
      by_cases hleftCover : TreeCovers levels (Merkle.childNode node false) leafIndex
      · have hleftLe : leftCache ≤ resultCache :=
          randomOracle_cache_le
            (do
              let right ← Merkle.treeNode parameter secret levels
                (Merkle.childNode node true)
              Hashing.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            leftCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hrestAll)
        exact ih (Merkle.childNode node false) (Nat.le_of_succ_le hlevels)
          hleftValid hleftCover initialCache leftCache left hleft (hleftLe.trans hle)
      · have hrightCover : TreeCovers levels (Merkle.childNode node true) leafIndex := by
          by_contra hrightCover
          simp only [hleftCover, hrightCover, if_false, zero_add] at hpartition
          omega
        have hrightLe : rightCache ≤ resultCache :=
          randomOracle_cache_le
            (Hashing.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            rightCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hnode)
        exact ih (Merkle.childNode node true) (Nat.le_of_succ_le hlevels)
          hrightValid hrightCover leftCache rightCache right hright (hrightLe.trans hle)

theorem rootTree_chain_query_cached
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (root : Digest) (cache : QueryCache HashSpec)
    (hmem : (root, cache) ∈ support
      ((simulateQ randomOracle
        (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
          OracleComp HashSpec Digest)).run ∅)) :
    ∃ output, cache
      (CacheView.chainInput parameter leafIndex chain step
        (Wots.walk (CacheView.chainStep cache parameter leafIndex chain)
          0 step.val (secret leafIndex chain))) = some output := by
  apply treeNode_chain_query_cached_in_largerCache parameter secret leafIndex chain step
    treeHeight Merkle.rootNode le_rfl
  · unfold TreeSubtreeValid Merkle.rootNode lifetime
    norm_num
  · unfold TreeCovers Merkle.rootNode
    constructor
    · simp
    · simpa [lifetime] using leafIndex.isLt
  · exact hmem
  · exact le_rfl

end Xmss.Generic.CacheReplay

namespace Xmss.Generic

variable [Code]

theorem Keygen.keygen_cache_has_chainInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Keygen.keygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep) :
    ∃ output, keyResult.2
      (CacheView.chainInput keyResult.1.2.parameter leafIndex chain step
        (Wots.walk
          (CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
          0 step.val (keyResult.1.2.chainStart leafIndex chain))) = some output := by
  obtain ⟨parameter, secret, root, hkey, hroot⟩ :=
    Keygen.keygen_support_rootTree keyResult hmem
  rw [hkey]
  exact CacheReplay.rootTree_chain_query_cached parameter secret leafIndex chain step
    root keyResult.2 hroot

theorem Keygen.keygen_cache_chainInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Keygen.keygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep) (value : Digest)
    (hne : value ≠ Wots.walk
      (CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
      0 step.val (keyResult.1.2.chainStart leafIndex chain)) :
    keyResult.2
      (CacheView.chainInput keyResult.1.2.parameter leafIndex chain step value) = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Keygen.keygen_cache_has_chainInput keyResult hmem leafIndex chain step
  cases hcandidate : keyResult.2
      (CacheView.chainInput keyResult.1.2.parameter leafIndex chain step value) with
  | none => rfl
  | some candidateOutput =>
      exfalso
      apply hne
      apply CacheView.chainInput_injective keyResult.1.2.parameter leafIndex chain step
      apply Keygen.keygen_cache_unique_chainAddress keyResult hmem leafIndex chain step
        (CacheView.chainInput keyResult.1.2.parameter leafIndex chain step value)
        (CacheView.chainInput keyResult.1.2.parameter leafIndex chain step
          (Wots.walk
            (CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
            0 step.val (keyResult.1.2.chainStart leafIndex chain)))
        candidateOutput honestOutput
      · simp [CacheView.chainInput]
      · simp [CacheView.chainInput]
      · exact hcandidate
      · exact hhonest

/-- Every positive honest chain value is the output of its preceding key-generation query. -/
theorem Keygen.keygen_cache_has_chainValue_preimage
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Keygen.keygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (digit : Digit)
    (hpositive : 0 < digit.val) :
    ∃ previous : ChainStep, ∃ output,
      previous.val + 1 = digit.val ∧
      keyResult.2
        (CacheView.chainInput keyResult.1.2.parameter leafIndex chain previous
          (Wots.walk
            (CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
            0 previous.val (keyResult.1.2.chainStart leafIndex chain))) = some output ∧
      output =
        Wots.signChain
          (CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
          digit (keyResult.1.2.chainStart leafIndex chain) := by
  let previous : ChainStep := ⟨digit.val - 1, by
    have hdigit := digit.isLt
    omega⟩
  obtain ⟨output, hcached⟩ :=
    Keygen.keygen_cache_has_chainInput keyResult hmem leafIndex chain previous
  refine ⟨previous, output, by dsimp only [previous]; omega, hcached, ?_⟩
  let step := CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain
  calc
    output = CacheView.digestAt keyResult.2
        (CacheView.chainInput keyResult.1.2.parameter leafIndex chain previous
          (Wots.walk step 0 previous.val
            (keyResult.1.2.chainStart leafIndex chain))) :=
      (CacheView.digestAt_eq_of_cache_eq_some hcached).symm
    _ = step previous.val
        (Wots.walk step 0 previous.val (keyResult.1.2.chainStart leafIndex chain)) := by
      symm
      exact CacheView.chainStep_eq keyResult.2 keyResult.1.2.parameter leafIndex chain
        previous.val _ previous.isLt
    _ = Wots.signChain step digit (keyResult.1.2.chainStart leafIndex chain) := by
      unfold Wots.signChain
      rw [show digit.val = previous.val + 1 by dsimp only [previous]; omega]
      simp only [Wots.walk, zero_add]

theorem Keygen.keygen_chainWalk_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Keygen.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1) :
    Wots.walk
        (CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
        0 steps (keyResult.1.2.chainStart leafIndex chain) =
      Wots.walk
        (CacheView.chainStep largerCache keyResult.1.2.parameter leafIndex chain)
        0 steps (keyResult.1.2.chainStart leafIndex chain) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      have hstep : steps < chainLength - 1 := by omega
      have ih' := ih (by omega)
      obtain ⟨output, hcached⟩ := Keygen.keygen_cache_has_chainInput keyResult hmem
        leafIndex chain ⟨steps, hstep⟩
      have hcachedLarger := hle hcached
      rw [ih'] at hcached hcachedLarger
      simp only [Wots.walk, zero_add]
      rw [ih']
      rw [CacheView.chainStep_eq _ _ _ _ _ _ hstep,
        CacheView.chainStep_eq _ _ _ _ _ _ hstep]
      rw [CacheView.digestAt_eq_of_cache_eq_some hcached,
        CacheView.digestAt_eq_of_cache_eq_some hcachedLarger]

end Xmss.Generic


namespace Xmss.Generic

variable [Code]

abbrev ChainEdgeIndex := LeafIndex × ChainStep

def chainTableEdgeInput
    (parameter : PublicParameter) (chain : ChainIndex)
    (table : ChainValueIndex → Digest) (edge : ChainEdgeIndex) : HashInput :=
  CacheView.chainInput parameter edge.1 chain edge.2
    (table (edge.1, chainStepDigit edge.2))

def chainStepNextDigit (step : ChainStep) : Digit :=
  ⟨step.val + 1, by
    have hstep := step.isLt
    omega⟩

def chainTableEdgeTarget
    (table : ChainValueIndex → Digest) (edge : ChainEdgeIndex) : Digest :=
  table (edge.1, chainStepNextDigit edge.2)

def ChainTableSeedsMatch
    (secretKey : SecretKey) (chain : ChainIndex)
    (table : ChainValueIndex → Digest) : Prop :=
  ∀ leafIndex, secretKey.chainStart leafIndex chain = table (leafIndex, ⟨0, by simp [chainLength]⟩)

def ChainTableEdgesMatch
    (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (chain : ChainIndex) (table : ChainValueIndex → Digest) : Prop :=
  ∀ edge, ∃ output,
    cache (chainTableEdgeInput parameter chain table edge) = some output ∧
      output = chainTableEdgeTarget table edge

theorem ChainTableEdgesMatch.mono
    {cache larger : QueryCache HashSpec} {parameter : PublicParameter}
    {chain : ChainIndex} {table : ChainValueIndex → Digest}
    (hmatch : ChainTableEdgesMatch cache parameter chain table)
    (hle : cache ≤ larger) :
    ChainTableEdgesMatch larger parameter chain table := by
  intro edge
  obtain ⟨output, hcached, htarget⟩ := hmatch edge
  exact ⟨output, hle hcached, htarget⟩

noncomputable local instance presamplingSampleableChainEdges :
    SampleableType (ChainEdgeIndex → Digest) :=
  SampleableType.ofFintype (ChainEdgeIndex → Digest)

abbrev FlatSecret := LeafIndex × ChainIndex → Digest

noncomputable local instance presamplingSampleableFlatSecret :
    SampleableType FlatSecret :=
  SampleableType.ofFintype FlatSecret

noncomputable local instance presamplingSampleableSecret :
    SampleableType (LeafIndex → ChainIndex → Digest) :=
  SampleableType.ofFintype (LeafIndex → ChainIndex → Digest)

def unflattenSecret (table : FlatSecret) :
    LeafIndex → ChainIndex → Digest := fun leafIndex chain => table (leafIndex, chain)

def flatSecretEquiv :
    (LeafIndex → ChainIndex → Digest) ≃ FlatSecret where
  toFun secret index := secret index.1 index.2
  invFun := unflattenSecret
  left_inv secret := by
    funext leafIndex chain
    rfl
  right_inv table := by
    funext index
    rfl

noncomputable def extractFixedChainSeeds
    (chain : ChainIndex) : List LeafIndex →
      ProbComp (List Digest × FlatSecret)
  | [] => do
      let table ← $ᵗ FlatSecret
      return ([], table)
  | leafIndex :: leafIndices => do
      let value ← $ᵗ Digest
      let rest ← extractFixedChainSeeds chain leafIndices
      return (value :: rest.1,
        Function.update rest.2 (leafIndex, chain) value)

@[simp]
theorem extractFixedChainSeeds_nil (chain : ChainIndex) :
    extractFixedChainSeeds chain [] = do
      let table ← $ᵗ FlatSecret
      return ([], table) := rfl

theorem extractFixedChainSeeds_cons
    (chain : ChainIndex) (leafIndex : LeafIndex) (leafIndices : List LeafIndex) :
    extractFixedChainSeeds chain (leafIndex :: leafIndices) = do
      let value ← $ᵗ Digest
      let rest ← extractFixedChainSeeds chain leafIndices
      return (value :: rest.1,
        Function.update rest.2 (leafIndex, chain) value) := rfl

def fixedChainSeedView (chain : ChainIndex) (leafIndices : List LeafIndex)
    (table : FlatSecret) : List Digest × FlatSecret :=
  (leafIndices.map (fun target => table (target, chain)), table)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1000000 in
/-- Exposing the selected chain's seed tape and patching it back into a uniform flat secret preserves the joint distribution of the tape read from that secret. -/
theorem evalDistEq_extractFixedChainSeeds_uniform
    (chain : ChainIndex) :
    ∀ (leafIndices : List LeafIndex), leafIndices.Nodup →
      extractFixedChainSeeds chain leafIndices =ᵈ
      fixedChainSeedView chain leafIndices <$> ($ᵗ FlatSecret) := by
  intro leafIndices
  induction leafIndices with
  | nil =>
      intro _hnodup
      simp only [extractFixedChainSeeds_nil, fixedChainSeedView, List.map_nil,
        map_eq_bind_pure_comp, Function.comp_def]
      exact .rfl
  | cons leafIndex leafIndices ih =>
      intro hnodup
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      have htailUpdate (table : FlatSecret) (value : Digest) :
          leafIndices.map (fun target =>
              Function.update table (leafIndex, chain) value (target, chain)) =
            leafIndices.map (fun target => table (target, chain)) := by
        apply List.map_congr_left
        intro target htarget
        rw [Function.update_of_ne]
        intro heq
        have htargetLeafIndex : target = leafIndex := congrArg Prod.fst heq
        subst target
        exact hnotMem htarget
      rw [extractFixedChainSeeds_cons]
      calc
        ($ᵗ Digest >>= fun value =>
            extractFixedChainSeeds chain leafIndices >>= fun rest =>
              pure (value :: rest.1,
                Function.update rest.2 (leafIndex, chain) value) :
              ProbComp (List Digest × FlatSecret)) =ᵈ
            ($ᵗ Digest >>= fun value =>
              (fixedChainSeedView chain leafIndices <$> ($ᵗ FlatSecret)) >>=
                  fun rest => pure (value :: rest.1,
                    Function.update rest.2 (leafIndex, chain) value) :
              ProbComp (List Digest × FlatSecret)) :=
          EvalDistEq.bind_right _ fun _ => (ih htailNodup).bind_left _
        _ = ($ᵗ Digest >>= fun value =>
              $ᵗ FlatSecret >>= fun table =>
                pure ((fun updated : FlatSecret =>
                  ((leafIndex :: leafIndices).map
                    (fun target => updated (target, chain)), updated))
                  (Function.update table (leafIndex, chain) value))) := by
          simp [fixedChainSeedView, htailUpdate]
        _ =ᵈ fixedChainSeedView chain (leafIndex :: leafIndices) <$>
              ($ᵗ FlatSecret) := by
          let _ : MeasurableSpace Digest := ⊤
          let _ : MeasurableSpace (List Digest × FlatSecret) := ⊤
          refine EvalDistEq.of_evalDist_eq ?_
          rw [map_eq_bind_pure_comp]
          exact OracleComp.evalDist_uniformSample_bind_update_map
            (R := Digest) SampleableType.evalDist_uniformSample
            SampleableType.evalDist_uniformSample (leafIndex, chain)
            (fixedChainSeedView chain (leafIndex :: leafIndices))

omit [Code] in
theorem evalDistEq_listOfFn_uniform_drawList (count : Nat) :
    List.ofFn <$> ($ᵗ (Fin count → Digest)) =ᵈ
      OracleComp.drawList ($ᵗ Digest) count :=
  (evalDistEq_drawList_uniform_uniformFunction Digest count).symm

omit [Code] in
/-- The output-measure form of `evalDistEq_listOfFn_uniform_drawList`. -/
theorem evalDist_listOfFn_uniform_eq_drawList (count : Nat) [MeasurableSpace (List Digest)] :
    𝒟[List.ofFn <$> ($ᵗ (Fin count → Digest))] =
      𝒟[OracleComp.drawList ($ᵗ Digest) count] :=
  (evalDistEq_listOfFn_uniform_drawList count).evalDist_eq

structure ProgrammedFixedChainKeygenView where
  publicKey : PublicKey
  secretKey : SecretKey
  cache : QueryCache HashSpec
  table : ChainValueIndex → Digest

noncomputable def actualFixedChainKeygen
    (chain : ChainIndex) : ProbComp ProgrammedFixedChainKeygenView := do
  let keyResult ← (simulateQ romImpl Keygen.keygen).run ∅
  return {
    publicKey := keyResult.1.1
    secretKey := keyResult.1.2
    cache := keyResult.2
    table := keygenChainValueTable keyResult.2 keyResult.1.2 chain
  }

noncomputable def explicitFixedChainKeygenFromSecret
    (parameter : PublicParameter) (chain : ChainIndex)
    (secret : LeafIndex → ChainIndex → Digest) :
    ProbComp ProgrammedFixedChainKeygenView := do
  let rootResult ← (simulateQ randomOracle
    (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
      OracleComp HashSpec Digest)).run ∅
  return {
    publicKey := ⟨rootResult.1, parameter⟩
    secretKey := (SecretKey.withoutPrecomputation parameter secret)
    cache := rootResult.2
    table := keygenChainValueTable rootResult.2 (SecretKey.withoutPrecomputation parameter secret) chain
  }

noncomputable def explicitFixedChainKeygen
    (chain : ChainIndex) : ProbComp ProgrammedFixedChainKeygenView := do
  let parameter ← Keygen.samplePublicParameter
  let secret ← Keygen.sampleSecret
  explicitFixedChainKeygenFromSecret parameter chain secret

theorem evalDistEq_actualFixedChainKeygen_explicit
    (chain : ChainIndex) :
    actualFixedChainKeygen chain =ᵈ explicitFixedChainKeygen chain := by
  unfold actualFixedChainKeygen explicitFixedChainKeygen
    explicitFixedChainKeygenFromSecret Keygen.keygen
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

set_option maxRecDepth 100000 in
theorem evalDistEq_unflatten_uniformFlatSecret_sampleSecret :
    unflattenSecret <$> ($ᵗ FlatSecret) =ᵈ Keygen.sampleSecret := by
  unfold Keygen.sampleSecret
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective
    (f := unflattenSecret) flatSecretEquiv.symm.bijective

noncomputable def flatExplicitFixedChainKeygen
    (chain : ChainIndex) : ProbComp ProgrammedFixedChainKeygenView := do
  let parameter ← Keygen.samplePublicParameter
  let flatSecret ← $ᵗ FlatSecret
  explicitFixedChainKeygenFromSecret parameter chain
    (unflattenSecret flatSecret)

theorem evalDistEq_explicitFixedChainKeygen_flat
    (chain : ChainIndex) :
    explicitFixedChainKeygen chain =ᵈ flatExplicitFixedChainKeygen chain := by
  unfold explicitFixedChainKeygen flatExplicitFixedChainKeygen
  refine EvalDistEq.bind_right _ fun parameter => ?_
  calc
    (Keygen.sampleSecret >>= fun secret =>
        explicitFixedChainKeygenFromSecret parameter chain secret) =ᵈ
        ((unflattenSecret <$> ($ᵗ FlatSecret)) >>= fun secret =>
          explicitFixedChainKeygenFromSecret parameter chain secret) :=
      evalDistEq_unflatten_uniformFlatSecret_sampleSecret.symm.bind_left _
    _ = (($ᵗ FlatSecret) >>= fun flatSecret =>
          explicitFixedChainKeygenFromSecret parameter chain
            (unflattenSecret flatSecret)) := by
      simp [map_eq_bind_pure_comp, bind_assoc]

noncomputable def extractedExplicitFixedChainKeygen
    (chain : ChainIndex) : ProbComp ProgrammedFixedChainKeygenView := do
  let parameter ← Keygen.samplePublicParameter
  let secretView ← extractFixedChainSeeds chain allLeafIndices
  explicitFixedChainKeygenFromSecret parameter chain
    (unflattenSecret secretView.2)

theorem evalDistEq_flatExplicitFixedChainKeygen_extracted
    (chain : ChainIndex) :
    flatExplicitFixedChainKeygen chain =ᵈ extractedExplicitFixedChainKeygen chain := by
  unfold flatExplicitFixedChainKeygen extractedExplicitFixedChainKeygen
  refine EvalDistEq.bind_right _ fun parameter => ?_
  symm
  calc
    (extractFixedChainSeeds chain allLeafIndices >>= fun secretView =>
        explicitFixedChainKeygenFromSecret parameter chain
          (unflattenSecret secretView.2)) =ᵈ
        ((fixedChainSeedView chain allLeafIndices <$>
          ($ᵗ FlatSecret)) >>= fun secretView =>
            explicitFixedChainKeygenFromSecret parameter chain
              (unflattenSecret secretView.2)) :=
      (evalDistEq_extractFixedChainSeeds_uniform chain allLeafIndices
        allLeafIndices_nodup).bind_left _
    _ = (($ᵗ FlatSecret) >>= fun flatSecret =>
          explicitFixedChainKeygenFromSecret parameter chain
            (unflattenSecret flatSecret)) := by
      simp [map_eq_bind_pure_comp, bind_assoc, fixedChainSeedView]

theorem evalDistEq_actualFixedChainKeygen_extracted
    (chain : ChainIndex) :
    actualFixedChainKeygen chain =ᵈ extractedExplicitFixedChainKeygen chain :=
  (evalDistEq_actualFixedChainKeygen_explicit chain).trans
    ((evalDistEq_explicitFixedChainKeygen_flat chain).trans
      (evalDistEq_flatExplicitFixedChainKeygen_extracted chain))

theorem keygenChainValueTable_seedsMatch
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (chain : ChainIndex) :
    ChainTableSeedsMatch secretKey chain
      (keygenChainValueTable cache secretKey chain) := by
  intro leafIndex
  simp [keygenChainValueTable]

set_option maxRecDepth 10000 in
theorem Keygen.keygenChainValueTable_edgesMatch
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Keygen.keygen).run ∅))
    (chain : ChainIndex) :
    ChainTableEdgesMatch keyResult.2 keyResult.1.2.parameter chain
      (keygenChainValueTable keyResult.2 keyResult.1.2 chain) := by
  intro edge
  let nextDigit := chainStepNextDigit edge.2
  have hpositive : 0 < nextDigit.val := by
    simp [nextDigit, chainStepNextDigit]
  obtain ⟨previous, output, hprevious, hcached, houtput⟩ :=
    Keygen.keygen_cache_has_chainValue_preimage keyResult hkeygen edge.1 chain
      nextDigit hpositive
  have hstep : previous = edge.2 := by
    apply Fin.ext
    dsimp only [nextDigit, chainStepNextDigit] at hprevious
    omega
  subst previous
  refine ⟨output, ?_, ?_⟩
  · simpa [chainTableEdgeInput, keygenChainValueTable, chainStepDigit] using hcached
  · simpa [chainTableEdgeTarget, keygenChainValueTable, nextDigit,
      Wots.signChain] using houtput

theorem CacheReplay.rootTree_chain_query_cached_from_cache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (initialCache : QueryCache HashSpec)
    (result : Digest × QueryCache HashSpec)
    (hresult : result ∈ support
      ((simulateQ randomOracle
        (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
          OracleComp HashSpec Digest)).run initialCache)) :
    ∃ output, result.2
      (CacheView.chainInput parameter leafIndex chain step
        (Wots.walk
          (CacheView.chainStep result.2 parameter leafIndex chain)
          0 step.val (secret leafIndex chain))) = some output := by
  apply CacheReplay.treeNode_chain_query_cached_in_largerCache
    parameter secret leafIndex chain step treeHeight Merkle.rootNode le_rfl
  · unfold TreeSubtreeValid Merkle.rootNode lifetime
    norm_num
  · unfold TreeCovers Merkle.rootNode
    constructor
    · simp
    · simpa [lifetime] using leafIndex.isLt
  · exact hresult
  · exact le_rfl

theorem evalDistEq_rootTree_run_chainHash_then_rootTree
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat)
    (previous : Digest)
    (initialCache prefixCache : QueryCache HashSpec)
    (hvalid : steps < chainLength - 1)
    (hprefix : (previous, prefixCache) ∈ support
      ((simulateQ randomOracle
        (Wots.chainWalk parameter leafIndex chain 0 steps
          (secret leafIndex chain) :
          OracleComp HashSpec Digest)).run initialCache)) :
    (simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run prefixCache =ᵈ
      ((simulateQ randomOracle
        (Hashing.chainHash parameter leafIndex chain
          ⟨steps, hvalid⟩ previous : OracleComp HashSpec Digest)).run
            prefixCache >>= fun hashResult =>
        (simulateQ randomOracle
          (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest)).run hashResult.2) := by
  let target := CacheView.chainInput parameter leafIndex chain
    ⟨steps, hvalid⟩ previous
  have hcached : ∀ result ∈ support
      ((simulateQ randomOracle
        (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
          OracleComp HashSpec Digest)).run prefixCache),
      ∃ output, result.2 target = some output := by
    intro result hresult
    have hprefixLe := CacheReplay.randomOracle_cache_le
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest) prefixCache result hresult
    have hreplay := CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
      (Wots.chainWalk parameter leafIndex chain 0 steps
        (secret leafIndex chain) :
        OracleComp HashSpec Digest)
      initialCache prefixCache result.2 previous hprefix hprefixLe
    rw [CacheReplay.eval_chainWalk] at hreplay
    obtain ⟨output, houtput⟩ :=
      CacheReplay.rootTree_chain_query_cached_from_cache
        parameter secret leafIndex chain ⟨steps, hvalid⟩
        prefixCache result hresult
    refine ⟨output, ?_⟩
    change result.2
      (CacheView.chainInput parameter leafIndex chain
        ⟨steps, hvalid⟩ previous) = some output
    rw [← hreplay]
    exact houtput
  calc
    (simulateQ randomOracle
        (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
          OracleComp HashSpec Digest)).run prefixCache =ᵈ
        ((randomOracle (spec := HashSpec) target).run prefixCache >>=
          fun queryResult =>
            (simulateQ randomOracle
              (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                OracleComp HashSpec Digest)).run queryResult.2) :=
      OracleComp.evalDistEq_randomOracle_run_query_then_of_cached
        (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
          OracleComp HashSpec Digest) prefixCache target hcached
    _ = ((simulateQ randomOracle
          (Hashing.chainHash parameter leafIndex chain
            ⟨steps, hvalid⟩ previous :
              OracleComp HashSpec Digest)).run prefixCache >>= fun hashResult =>
          (simulateQ randomOracle
            (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
              OracleComp HashSpec Digest)).run hashResult.2) := by
      simp [Hashing.chainHash, Hashing.tweakableHash, Hashing.oracleHash,
        target, CacheView.chainInput]

theorem evalDistEq_rootTree_run_chainWalk_then_rootTree
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1)
    (initialCache : QueryCache HashSpec) :
    (simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run initialCache =ᵈ
      ((simulateQ randomOracle
        (Wots.chainWalk parameter leafIndex chain 0 steps
          (secret leafIndex chain) : OracleComp HashSpec Digest)).run initialCache >>=
            fun chainResult =>
        (simulateQ randomOracle
          (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest)).run chainResult.2) := by
  induction steps generalizing initialCache with
  | zero =>
      simp [Wots.chainWalk]
  | succ steps ih =>
      have hvalid : steps < chainLength - 1 := by omega
      calc
        (simulateQ randomOracle
            (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
              OracleComp HashSpec Digest)).run initialCache =ᵈ
            ((simulateQ randomOracle
              (Wots.chainWalk parameter leafIndex chain 0 steps
                (secret leafIndex chain) : OracleComp HashSpec Digest)).run
                  initialCache >>= fun prefixResult =>
              (simulateQ randomOracle
                (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                  OracleComp HashSpec Digest)).run prefixResult.2) :=
          ih (by omega) initialCache
        _ =ᵈ ((simulateQ randomOracle
              (Wots.chainWalk parameter leafIndex chain 0 steps
                (secret leafIndex chain) : OracleComp HashSpec Digest)).run
                  initialCache >>= fun prefixResult =>
              (simulateQ randomOracle
                (Hashing.chainHash parameter leafIndex chain ⟨steps, hvalid⟩
                  prefixResult.1 : OracleComp HashSpec Digest)).run
                    prefixResult.2 >>= fun hashResult =>
              (simulateQ randomOracle
                (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                  OracleComp HashSpec Digest)).run hashResult.2) :=
          OracleComp.EvalDistEq.bind_congr_of_support _ fun prefixResult hprefix =>
            evalDistEq_rootTree_run_chainHash_then_rootTree
              parameter secret leafIndex chain steps prefixResult.1 initialCache
              prefixResult.2 hvalid hprefix
        _ = ((simulateQ randomOracle
              (Wots.chainWalk parameter leafIndex chain 0 (steps + 1)
                (secret leafIndex chain) : OracleComp HashSpec Digest)).run
                  initialCache >>= fun chainResult =>
              (simulateQ randomOracle
                (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                  OracleComp HashSpec Digest)).run chainResult.2) := by
          rw [Wots.chainWalk.eq_2, simulateQ_bind, StateT.run_bind]
          simp only [zero_add]
          simp only [hvalid, ↓reduceDIte, bind_assoc]

/-- The output-measure form of `evalDistEq_rootTree_run_chainWalk_then_rootTree`. -/
theorem evalDist_rootTree_run_eq_chainWalk_then_rootTree
    [MeasurableSpace (Digest × QueryCache HashSpec)]
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1)
    (initialCache : QueryCache HashSpec) :
    𝒟[(simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run initialCache] =
      𝒟[(simulateQ randomOracle
        (Wots.chainWalk parameter leafIndex chain 0 steps
          (secret leafIndex chain) : OracleComp HashSpec Digest)).run initialCache >>=
            fun chainResult =>
        (simulateQ randomOracle
          (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest)).run chainResult.2] :=
  (evalDistEq_rootTree_run_chainWalk_then_rootTree parameter secret leafIndex chain steps
    hsteps initialCache).evalDist_eq

theorem Wots.chainTrajectory_back_map_eq_chainWalk
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    Vector.back <$> Wots.chainTrajectory parameter leafIndex chain position steps value =
      (Wots.chainWalk parameter leafIndex chain position steps value :
        OracleComp HashSpec Digest) := by
  induction steps with
  | zero =>
      rw [Wots.chainTrajectory_zero]
      simp only [map_pure, Wots.chainWalk]
      simp [Vector.back_ofFn]
  | succ steps ih =>
      calc
        Vector.back <$>
            Wots.chainTrajectory parameter leafIndex chain position
              (steps + 1) value =
            (Vector.back <$> Wots.chainTrajectory parameter leafIndex chain
              position steps value) >>= fun previous =>
              if hvalid : position + steps < chainLength - 1 then
                Hashing.chainHash parameter leafIndex chain
                  ⟨position + steps, hvalid⟩ previous
              else pure 0 := by
          rw [Wots.chainTrajectory_succ]
          by_cases hvalid : position + steps < chainLength - 1
          · simp [hvalid, map_eq_bind_pure_comp, bind_assoc]
          · simp [hvalid, map_eq_bind_pure_comp, bind_assoc]
        _ = Wots.chainWalk parameter leafIndex chain position
            (steps + 1) value := by
          rw [ih]
          rfl

theorem evalDistEq_chainTrajectory_run_cache_chainWalk_run_cache
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest)
    (initialCache : QueryCache HashSpec) :
    (fun result : Vector Digest (steps + 1) × QueryCache HashSpec =>
      (result.1.back, result.2)) <$>
        (simulateQ randomOracle
          (Wots.chainTrajectory parameter leafIndex chain position steps value)).run
            initialCache =ᵈ
      (simulateQ randomOracle
        (Wots.chainWalk parameter leafIndex chain position steps value :
          OracleComp HashSpec Digest)).run initialCache := by
  rw [← StateT.run_map, ← simulateQ_map, Wots.chainTrajectory_back_map_eq_chainWalk]

/-- The output-measure form of `evalDistEq_chainTrajectory_run_cache_chainWalk_run_cache`. -/
theorem evalDist_chainTrajectory_run_cache_eq_chainWalk_run_cache
    [MeasurableSpace (Digest × QueryCache HashSpec)]
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest)
    (initialCache : QueryCache HashSpec) :
    𝒟[(fun result : Vector Digest (steps + 1) × QueryCache HashSpec =>
      (result.1.back, result.2)) <$>
        (simulateQ randomOracle
          (Wots.chainTrajectory parameter leafIndex chain position steps value)).run
            initialCache] =
      𝒟[(simulateQ randomOracle
        (Wots.chainWalk parameter leafIndex chain position steps value :
          OracleComp HashSpec Digest)).run initialCache] :=
  (evalDistEq_chainTrajectory_run_cache_chainWalk_run_cache parameter leafIndex chain
    position steps value initialCache).evalDist_eq

theorem evalDistEq_rootTree_run_chainTrajectory_then_rootTree
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1)
    (initialCache : QueryCache HashSpec) :
    (simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run initialCache =ᵈ
      ((simulateQ randomOracle
        (Wots.chainTrajectory parameter leafIndex chain 0 steps
          (secret leafIndex chain))).run initialCache >>= fun trajectoryResult =>
        (simulateQ randomOracle
          (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest)).run trajectoryResult.2) := by
  calc
    (simulateQ randomOracle
        (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
          OracleComp HashSpec Digest)).run initialCache =ᵈ
        ((simulateQ randomOracle
          (Wots.chainWalk parameter leafIndex chain 0 steps
            (secret leafIndex chain) : OracleComp HashSpec Digest)).run initialCache >>=
              fun chainResult =>
          (simulateQ randomOracle
            (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
              OracleComp HashSpec Digest)).run chainResult.2) :=
      evalDistEq_rootTree_run_chainWalk_then_rootTree parameter secret leafIndex
        chain steps hsteps initialCache
    _ =ᵈ (((fun result : Vector Digest (steps + 1) × QueryCache HashSpec =>
          (result.1.back, result.2)) <$>
            (simulateQ randomOracle
              (Wots.chainTrajectory parameter leafIndex chain 0 steps
                (secret leafIndex chain))).run initialCache) >>= fun chainResult =>
          (simulateQ randomOracle
            (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
              OracleComp HashSpec Digest)).run chainResult.2) :=
      (evalDistEq_chainTrajectory_run_cache_chainWalk_run_cache parameter leafIndex chain
        0 steps (secret leafIndex chain) initialCache).symm.bind_left _
    _ = ((simulateQ randomOracle
          (Wots.chainTrajectory parameter leafIndex chain 0 steps
            (secret leafIndex chain))).run initialCache >>= fun trajectoryResult =>
          (simulateQ randomOracle
            (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
              OracleComp HashSpec Digest)).run trajectoryResult.2) := by
      simp [map_eq_bind_pure_comp, bind_assoc]

noncomputable def Wots.fixedSeedChainTrajectoriesFromCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    QueryCache HashSpec → List LeafIndex →
      ProbComp (List (Vector Digest (steps + 1)) × QueryCache HashSpec)
  | cache, [] => pure ([], cache)
  | cache, leafIndex :: leafIndices => do
      let first ← (simulateQ randomOracle
        (Wots.chainTrajectory parameter leafIndex chain 0 steps
          (secret leafIndex chain))).run cache
      let rest ← Wots.fixedSeedChainTrajectoriesFromCache
        parameter secret chain steps first.2 leafIndices
      return (first.1 :: rest.1, rest.2)

@[simp]
theorem Wots.fixedSeedChainTrajectoriesFromCache_nil
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (cache : QueryCache HashSpec) :
    Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain steps
      cache [] = pure ([], cache) := rfl

theorem Wots.fixedSeedChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (leafIndices : List LeafIndex) :
    Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain steps
      cache (leafIndex :: leafIndices) = (do
        let first ← (simulateQ randomOracle
          (Wots.chainTrajectory parameter leafIndex chain 0 steps
            (secret leafIndex chain))).run cache
        let rest ← Wots.fixedSeedChainTrajectoriesFromCache
          parameter secret chain steps first.2 leafIndices
        return (first.1 :: rest.1, rest.2)) := rfl

set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
theorem Wots.fixedSeedChainTrajectoriesFromCache_support_info
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    ∀ (leafIndices : List LeafIndex) (cache : QueryCache HashSpec)
      (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec),
      result ∈ support
        (Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
          steps cache leafIndices) →
      cache ≤ result.2 ∧ result.1.length = leafIndices.length ∧
        List.Forall₂
          (fun leafIndex trajectory =>
            evalWithAnswerFn (CacheReplay.answerFn result.2)
              (Wots.chainTrajectory parameter leafIndex chain 0 steps
                (secret leafIndex chain)) = trajectory)
          leafIndices result.1 := by
  intro leafIndices
  induction leafIndices with
  | nil =>
      intro cache result hresult
      simp only [Wots.fixedSeedChainTrajectoriesFromCache_nil,
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨le_rfl, rfl, List.Forall₂.nil⟩
  | cons leafIndex leafIndices ih =>
      intro cache result hresult
      rw [Wots.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      obtain ⟨hfirstCacheLe, hlength, hpairs⟩ :=
        ih first.2 rest hrest
      constructor
      · exact (CacheReplay.randomOracle_cache_le
          (Wots.chainTrajectory parameter leafIndex chain 0 steps
            (secret leafIndex chain)) cache first hfirst).trans hfirstCacheLe
      · constructor
        · simp [hlength]
        · apply List.Forall₂.cons
          · exact CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
              (Wots.chainTrajectory parameter leafIndex chain 0 steps
                (secret leafIndex chain)) cache first.2 rest.2 first.1 hfirst
                hfirstCacheLe
          · exact hpairs

set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
theorem Wots.fixedSeedChainTrajectoriesFromCache_replay_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    ∀ (leafIndices : List LeafIndex) (cache : QueryCache HashSpec)
      (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec)
      (largerCache : QueryCache HashSpec),
      result ∈ support
        (Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
          steps cache leafIndices) →
      result.2 ≤ largerCache →
      List.Forall₂
        (fun leafIndex trajectory =>
          evalWithAnswerFn (CacheReplay.answerFn largerCache)
            (Wots.chainTrajectory parameter leafIndex chain 0 steps
              (secret leafIndex chain)) = trajectory)
        leafIndices result.1 := by
  intro leafIndices
  induction leafIndices with
  | nil =>
      intro cache result largerCache hresult _hle
      simp only [Wots.fixedSeedChainTrajectoriesFromCache_nil,
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact List.Forall₂.nil
  | cons leafIndex leafIndices ih =>
      intro cache result largerCache hresult hlarger
      rw [Wots.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      have hrestInfo :=
        Wots.fixedSeedChainTrajectoriesFromCache_support_info parameter
          secret chain steps leafIndices first.2 rest hrest
      apply List.Forall₂.cons
      · exact CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
          (Wots.chainTrajectory parameter leafIndex chain 0 steps
            (secret leafIndex chain)) cache first.2 largerCache first.1 hfirst
            (hrestInfo.1.trans hlarger)
      · exact ih first.2 rest largerCache hrest hlarger

theorem Wots.fixedSeedChainTrajectoriesFromCache_table_eq_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex)
    (result : List FullChainTrajectory × QueryCache HashSpec)
    (largerCache : QueryCache HashSpec)
    (hresult : result ∈ support
      (Wots.fixedSeedChainTrajectoriesFromCache parameter secret chain
        (chainLength - 1) ∅ allLeafIndices))
    (hle : result.2 ≤ largerCache) :
    chainValueTableOfList result.1 =
      keygenChainValueTable largerCache (SecretKey.withoutPrecomputation parameter secret) chain := by
  have hinfo := Wots.fixedSeedChainTrajectoriesFromCache_support_info
    parameter secret chain (chainLength - 1) allLeafIndices ∅ result hresult
  have hpairs :=
    Wots.fixedSeedChainTrajectoriesFromCache_replay_in_largerCache
      parameter secret chain (chainLength - 1) allLeafIndices ∅ result largerCache
      hresult hle
  funext index
  unfold chainValueTableOfList
  split
  · rename_i htableLength
    let position := leafIndexPosition index.1
    have hresultPosition : position.val < result.1.length := by
      rw [← htableLength]
      exact position.isLt
    have hpair := hpairs.get position.isLt hresultPosition
    have hleafIndex : allLeafIndices.get position = index.1 := by
      exact allLeafIndices_get_leafIndexPosition index.1
    rw [hleafIndex] at hpair
    have hvalue := congrArg
      (fun trajectory : FullChainTrajectory =>
        trajectory[index.2.val]'(by
          have hdigit := index.2.isLt
          omega)) hpair
    rw [Wots.chainTrajectory_getElem] at hvalue
    exact hvalue.symm
  · rename_i htableLength
    exact (htableLength hinfo.2.1.symm).elim

theorem evalDistEq_rootTree_run_fixedSeedTrajectories_then_rootTree
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1)
    (leafIndices : List LeafIndex) (initialCache : QueryCache HashSpec) :
    (simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run initialCache =ᵈ
      (Wots.fixedSeedChainTrajectoriesFromCache
        parameter secret chain steps initialCache leafIndices >>= fun trajectoryResult =>
        (simulateQ randomOracle
          (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest)).run trajectoryResult.2) := by
  induction leafIndices generalizing initialCache with
  | nil =>
      simp
  | cons leafIndex leafIndices ih =>
      calc
        (simulateQ randomOracle
            (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
              OracleComp HashSpec Digest)).run initialCache =ᵈ
            ((simulateQ randomOracle
              (Wots.chainTrajectory parameter leafIndex chain 0 steps
                (secret leafIndex chain))).run initialCache >>= fun first =>
              (simulateQ randomOracle
                (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                  OracleComp HashSpec Digest)).run first.2) :=
          evalDistEq_rootTree_run_chainTrajectory_then_rootTree
            parameter secret leafIndex chain steps hsteps initialCache
        _ =ᵈ ((simulateQ randomOracle
              (Wots.chainTrajectory parameter leafIndex chain 0 steps
                (secret leafIndex chain))).run initialCache >>= fun first =>
              Wots.fixedSeedChainTrajectoriesFromCache
                parameter secret chain steps first.2 leafIndices >>= fun rest =>
              (simulateQ randomOracle
                (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                  OracleComp HashSpec Digest)).run rest.2) :=
          EvalDistEq.bind_right _ fun first => ih first.2
        _ = (Wots.fixedSeedChainTrajectoriesFromCache parameter
              secret chain steps initialCache (leafIndex :: leafIndices) >>=
                fun trajectoryResult =>
              (simulateQ randomOracle
                (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
                  OracleComp HashSpec Digest)).run trajectoryResult.2) := by
          rw [Wots.fixedSeedChainTrajectoriesFromCache_cons]
          simp only [bind_assoc, pure_bind]

/-- The output-measure form of `evalDistEq_rootTree_run_fixedSeedTrajectories_then_rootTree`. -/
theorem evalDist_rootTree_run_eq_fixedSeedTrajectories_then_rootTree
    [MeasurableSpace (Digest × QueryCache HashSpec)]
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1)
    (leafIndices : List LeafIndex) (initialCache : QueryCache HashSpec) :
    𝒟[(simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run initialCache] =
      𝒟[Wots.fixedSeedChainTrajectoriesFromCache
        parameter secret chain steps initialCache leafIndices >>= fun trajectoryResult =>
        (simulateQ randomOracle
          (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest)).run trajectoryResult.2] :=
  (evalDistEq_rootTree_run_fixedSeedTrajectories_then_rootTree parameter secret chain steps
    hsteps leafIndices initialCache).evalDist_eq

noncomputable def chronologicallyWarmedExtractedFixedChainKeygen
    (chain : ChainIndex) : ProbComp ProgrammedFixedChainKeygenView := do
  let parameter ← Keygen.samplePublicParameter
  let secretView ← extractFixedChainSeeds chain allLeafIndices
  let secret := unflattenSecret secretView.2
  let rootResult ← (do
    let trajectoryResult ← Wots.fixedSeedChainTrajectoriesFromCache
      parameter secret chain (chainLength - 1) ∅ allLeafIndices
    (simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run trajectoryResult.2)
  return {
    publicKey := ⟨rootResult.1, parameter⟩
    secretKey := (SecretKey.withoutPrecomputation parameter secret)
    cache := rootResult.2
    table := keygenChainValueTable rootResult.2 (SecretKey.withoutPrecomputation parameter secret) chain
  }

theorem evalDistEq_extractedFixedChainKeygen_chronologicallyWarmed
    (chain : ChainIndex) :
    extractedExplicitFixedChainKeygen chain =ᵈ
      chronologicallyWarmedExtractedFixedChainKeygen chain := by
  unfold extractedExplicitFixedChainKeygen
    chronologicallyWarmedExtractedFixedChainKeygen
    explicitFixedChainKeygenFromSecret
  refine EvalDistEq.bind_right _ fun parameter => ?_
  refine EvalDistEq.bind_right _ fun secretView => ?_
  let secret := unflattenSecret secretView.2
  let makeView : Digest × QueryCache HashSpec →
      ProbComp ProgrammedFixedChainKeygenView := fun rootResult =>
    pure ({
      publicKey := ⟨rootResult.1, parameter⟩
      secretKey := (SecretKey.withoutPrecomputation parameter secret)
      cache := rootResult.2
      table := keygenChainValueTable rootResult.2 (SecretKey.withoutPrecomputation parameter secret) chain
    } : ProgrammedFixedChainKeygenView)
  change ((simulateQ randomOracle
      (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
        OracleComp HashSpec Digest)).run ∅ >>= makeView) =ᵈ
    ((Wots.fixedSeedChainTrajectoriesFromCache parameter secret
      chain (chainLength - 1) ∅ allLeafIndices >>= fun trajectoryResult =>
        (simulateQ randomOracle
          (Merkle.treeNode parameter secret treeHeight Merkle.rootNode :
            OracleComp HashSpec Digest)).run trajectoryResult.2) >>= makeView)
  exact (evalDistEq_rootTree_run_fixedSeedTrajectories_then_rootTree
    parameter secret chain (chainLength - 1) le_rfl allLeafIndices ∅).bind_left _

theorem evalDistEq_actualFixedChainKeygen_chronologicallyWarmed
    (chain : ChainIndex) :
    actualFixedChainKeygen chain =ᵈ chronologicallyWarmedExtractedFixedChainKeygen chain :=
  (evalDistEq_actualFixedChainKeygen_extracted chain).trans
    (evalDistEq_extractedFixedChainKeygen_chronologicallyWarmed chain)

/-- The output-measure form of `evalDistEq_actualFixedChainKeygen_chronologicallyWarmed`. -/
theorem evalDist_actualFixedChainKeygen_eq_chronologicallyWarmed
    [MeasurableSpace ProgrammedFixedChainKeygenView] (chain : ChainIndex) :
    𝒟[actualFixedChainKeygen chain] =
      𝒟[chronologicallyWarmedExtractedFixedChainKeygen chain] :=
  (evalDistEq_actualFixedChainKeygen_chronologicallyWarmed chain).evalDist_eq

end Xmss.Generic
