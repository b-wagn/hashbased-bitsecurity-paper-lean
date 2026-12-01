import Xmss.Proof.Checksum.HiddenSibling.RootSplit
import Xmss.Proof.Checksum.HiddenSibling.Forwarding
import Xmss.Proof.Checksum.Code
import Xmss.Proof.Checksum.EncodingProbability

/-!
# The hidden top sibling

An adversary without signing requests sees only the public key and the answers to its own hash
queries. Unless one of its queries is a key-generation input, it runs as from an empty cache
(`IdealCoupling.lean`), where its forgery depends on the root and the parameter only. The top
children of the tree are independent of the root (`RootSplit.lean`) and unpredictable
(`FreshOutput.lean`), and so is each key-generation input (`KeygenHit.lean`). Hence the forged
top sibling is the honest one with probability at most `(D + 1) / 2^128` for `D` direct hash
queries (`hiddenSibling_le`).
-/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.Checksum.HiddenSibling

/-- The forged top sibling is the honest one. -/
def HiddenSiblingGuessed (cache : QueryCache HashSpec) (secretKey : Generic.SecretKey)
    (forgery : Forgery) : Prop :=
  forgery.signature.authPath topLevel =
    honestSibling cache secretKey.parameter secretKey.chainStart forgery.epoch

/-! ## Summation helpers -/

theorem probEvent_exists_mem_le {α β : Type} (computation : ProbComp α) (inputs : List β)
    (event : β → α → Prop) :
    Pr{let a ← computation}[∃ input ∈ inputs, event input a] ≤
      (inputs.map fun input => Pr{let x ← computation}[(event input) x]).sum := by
  induction inputs with
  | nil => simp
  | cons head tail ih =>
      calc
        _ ≤ Pr{let a ← computation}[event head a ∨ ∃ input ∈ tail, event input a] :=
          prEvent_mono _ _ _ fun a ha => by simpa using ha
        _ ≤ Pr{let x ← computation}[(event head) x] +
              Pr{let a ← computation}[∃ input ∈ tail, event input a] :=
          prEvent_or_le _ _ _
        _ ≤ _ := by
          simp only [List.map_cons, List.sum_cons]
          gcongr

theorem probEvent_const_uniform {α : Type} [SampleableType α] (event : Prop) [Decidable event] :
    Pr{let _ ← $ᵗ α}[event] = if event then 1 else 0 := by
  split_ifs with hevent
  · exact (OracleComp.prEvent_eq_one_iff _ _).mpr fun _ _ => hevent
  · exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => hevent h

/-! ## Events of the key-generation cache that ignore the root -/

/-- The two subtrees of key generation, with the chain starts. -/
noncomputable def subtrees (parameter : PublicParameter) :
    ProbComp ((LeafIndex → ChainIndex → Digest) ×
      (Digest × QueryCache HashSpec) × (Digest × QueryCache HashSpec)) := do
  let secret ← Keygen.sampleSecret
  let left ← (simulateQ randomOracle
    (Generic.Merkle.treeNode parameter secret (treeHeight - 1)
      (Generic.Merkle.childNode Generic.Merkle.rootNode false) : OracleComp HashSpec Digest)).run ∅
  let right ← (simulateQ randomOracle
    (Generic.Merkle.treeNode parameter secret (treeHeight - 1)
      (Generic.Merkle.childNode Generic.Merkle.rootNode true) : OracleComp HashSpec Digest)).run left.2
  pure (secret, left, right)

/-- The key-generation cache with the top output `output`. -/
def splitCache (parameter : PublicParameter)
    (sample : (LeafIndex → ChainIndex → Digest) ×
      (Digest × QueryCache HashSpec) × (Digest × QueryCache HashSpec))
    (output : Digest) : QueryCache HashSpec :=
  sample.2.2.2.cacheQuery (topInput parameter sample.2.1.1 sample.2.2.1) output

/-- Key generation with the chain starts, for a fixed parameter. -/
noncomputable def keygenTree (parameter : PublicParameter) :
    ProbComp ((LeafIndex → ChainIndex → Digest) × (Digest × QueryCache HashSpec)) := do
  let secret ← Keygen.sampleSecret
  let tree ← (simulateQ randomOracle
    (Generic.Merkle.treeNode parameter secret treeHeight Generic.Merkle.rootNode :
      OracleComp HashSpec Digest)).run ∅
  pure (secret, tree)

theorem evalDistEq_keygenTree_split (parameter : PublicParameter) :
    keygenTree parameter =ᵈ
      (subtrees parameter >>= fun sample =>
        (fun output => (sample.1, (output, splitCache parameter sample output))) <$>
          ($ᵗ Digest)) := by
  unfold keygenTree subtrees
  simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun secret => ?_
  refine ((evalDistEq_rootTree_split parameter secret).bind_left _).trans ?_
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.rfl

theorem evalDist_keygenTree_split
    [MeasurableSpace ((LeafIndex → ChainIndex → Digest) × Digest × QueryCache HashSpec)]
    (parameter : PublicParameter) :
    𝒟[keygenTree parameter] =
      𝒟[subtrees parameter >>= fun sample =>
        (fun output => (sample.1, (output, splitCache parameter sample output))) <$>
          ($ᵗ Digest)] :=
  (evalDistEq_keygenTree_split parameter).evalDist_eq

/-- An event of the key-generation cache that does not depend on the root has the probability
of the same event with the root resampled. -/
theorem probEvent_subtrees_eq_keygenTree (parameter : PublicParameter)
    (event : (LeafIndex → ChainIndex → Digest) → QueryCache HashSpec → Prop)
    (hinvariant : ∀ sample ∈ support (subtrees parameter), ∀ output output',
      event sample.1 (splitCache parameter sample output) ↔
        event sample.1 (splitCache parameter sample output'))
    (output : Digest) :
    Pr{let sample ← subtrees parameter}[event sample.1 (splitCache parameter sample output)] =
      Pr{let result ← keygenTree parameter}[event result.1 result.2.2] := by
  classical
  rw [(evalDistEq_keygenTree_split parameter).prEvent_eq
      (fun result => event result.1 result.2.2),
    OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  refine tsum_congr fun sample => ?_
  by_cases hsample : sample ∈ support (subtrees parameter)
  · rw [prEvent_map]
    have hconst : Pr{let x ← $ᵗ Digest}[event sample.1 (splitCache parameter sample x)] =
        Pr{let _ ← $ᵗ Digest}[event sample.1 (splitCache parameter sample output)] :=
      prEvent_congr _ _ _ fun output' => hinvariant sample hsample output' output
    rw [hconst, probEvent_const_uniform]
    split_ifs <;> simp
  · rw [(prEvent_eq_zero_of_not_mem_support _) hsample, zero_mul, ite_self]

/-- The honest top children in the split cache are the subtree outputs. -/
theorem honestChild_splitCache (parameter : PublicParameter)
    (sample : (LeafIndex → ChainIndex → Digest) ×
      (Digest × QueryCache HashSpec) × (Digest × QueryCache HashSpec))
    (hsample : sample ∈ support (subtrees parameter)) (output : Digest) (right : Bool) :
    honestChild (splitCache parameter sample output) parameter sample.1 right =
      if right then sample.2.2.1 else sample.2.1.1 := by
  unfold subtrees at hsample
  simp only [bind_pure_comp, support_bind, support_map, Set.mem_iUnion, Set.mem_image,
    exists_prop] at hsample
  obtain ⟨secret, _, left, hleft, right', hright, rfl⟩ := hsample
  have hnone := topInput_none_of_subtrees parameter secret left right' hleft hright _
    (atHashAddress_topInput parameter left.1 right'.1)
  have hrightLe : right'.2 ≤ splitCache parameter (secret, left, right') output :=
    QueryCache.le_cacheQuery _ hnone
  have hleftLe : left.2 ≤ splitCache parameter (secret, left, right') output :=
    (CacheReplay.randomOracle_cache_le _ left.2 right' hright).trans hrightLe
  unfold honestChild
  cases right
  · have heval := CacheReplay.eval_answerFn_largerCache_eq_of_mem_support _ ∅ left.2 _
      left.1 hleft hleftLe
    rw [CacheReplay.eval_treeNode] at heval
    simpa using heval
  · have heval := CacheReplay.eval_answerFn_largerCache_eq_of_mem_support _ left.2
      right'.2 _ right'.1 hright hrightLe
    rw [CacheReplay.eval_treeNode] at heval
    simpa using heval

theorem splitCache_ne_none_iff (parameter : PublicParameter)
    (sample : (LeafIndex → ChainIndex → Digest) ×
      (Digest × QueryCache HashSpec) × (Digest × QueryCache HashSpec))
    (output : Digest) (input : HashInput) :
    splitCache parameter sample output input ≠ none ↔
      input = topInput parameter sample.2.1.1 sample.2.2.1 ∨ sample.2.2.2 input ≠ none := by
  unfold splitCache
  by_cases heq : input = topInput parameter sample.2.1.1 sample.2.2.1
  · subst input
    simp
  · rw [QueryCache.cacheQuery_of_ne _ _ heq]
    simp [heq]

/-! ## The bounds for one parameter -/

theorem probEvent_keygenTree_honestSibling_le (parameter : PublicParameter)
    (leafIndex : LeafIndex) (target : Digest) :
    Pr{let result ← keygenTree parameter}[honestSibling result.2.2 parameter result.1 leafIndex = target] ≤ digestInverse := by
  unfold keygenTree
  rw [OracleComp.prEvent_bind_eq_tsum]
  refine tsum_probOutput_mul_le_of_mem_support _ _ _ fun secret _ => ?_
  rw [bind_pure_comp, prEvent_map]
  have hvalid : TreeSubtreeValid ((treeHeight - 1) + 1) Generic.Merkle.rootNode := by
    unfold TreeSubtreeValid Generic.Merkle.rootNode lifetime
    norm_num [treeHeight]
  exact probEvent_rootTree_treeNode_le parameter secret (treeHeight - 1) _ (by omega)
    (childNode_subtreeValid _ _ _ hvalid) target

theorem probEvent_subtrees_honestSibling_le (parameter : PublicParameter)
    (output : Digest) (leafIndex : LeafIndex) (target : Digest) :
    Pr{let sample ← subtrees parameter}[honestSibling (splitCache parameter sample output) parameter sample.1
        leafIndex = target] ≤ digestInverse := by
  rw [probEvent_subtrees_eq_keygenTree parameter
    (fun secret cache => honestSibling cache parameter secret leafIndex = target)
    (fun sample hsample output output' => by
      simp only [honestSibling, honestChild_splitCache parameter sample hsample])]
  exact probEvent_keygenTree_honestSibling_le parameter leafIndex target

theorem probEvent_subtrees_cached_le (parameter : PublicParameter) (output : Digest)
    (input : HashInput) :
    Pr{let sample ← subtrees parameter}[splitCache parameter sample output input ≠ none] ≤
      digestInverse := by
  rw [probEvent_subtrees_eq_keygenTree parameter (fun _ cache => cache input ≠ none)
    (fun sample _ output output' => by
      simp only [splitCache_ne_none_iff])]
  exact probEvent_keygenTree_cached_le parameter input

/-- For a fixed root output and a fixed run of the adversary from the empty cache with at most
`D` cached inputs, the honest key generation below the root makes the forged sibling honest, or
caches one of those inputs, with probability at most `(D + 1) / 2^128`. -/
theorem probEvent_subtrees_ideal_le (parameter : PublicParameter) (output : Digest)
    (forgery : Forgery) (finalCache : QueryCache HashSpec) (D : ℕ)
    (hinputs : ∃ inputs : List HashInput, inputs.length ≤ D ∧
      ∀ input, finalCache input ≠ none → input ∈ inputs) :
    Pr{let sample ← subtrees parameter}[HiddenSiblingGuessed (splitCache parameter sample output)
          (Generic.SecretKey.withoutPrecomputation parameter sample.1) forgery ∨
        HitsCache (splitCache parameter sample output) finalCache] ≤
      ((D + 1 : ℕ) : ℝ≥0∞) * digestInverse := by
  obtain ⟨inputs, hlength, hcover⟩ := hinputs
  calc
    _ ≤ Pr{let sample ← subtrees parameter}[honestSibling (splitCache parameter sample output) parameter sample.1
            forgery.epoch = forgery.signature.authPath topLevel] +
          Pr{let sample ← subtrees parameter}[∃ input ∈ inputs,
            splitCache parameter sample output input ≠ none] := by
      refine (prEvent_mono _ _ _ fun sample hevent => ?_).trans (prEvent_or_le _ _ _)
      rcases hevent with hguess | ⟨input, hfinal, hcached⟩
      · exact Or.inl hguess.symm
      · exact Or.inr ⟨input, hcover input hfinal, hcached⟩
    _ ≤ digestInverse + (inputs.map fun input =>
          Pr{let sample ← subtrees parameter}[splitCache parameter sample output input ≠ none]).sum :=
      add_le_add (probEvent_subtrees_honestSibling_le parameter output forgery.epoch _)
        (probEvent_exists_mem_le _ inputs _)
    _ ≤ digestInverse + inputs.length * digestInverse := by
      gcongr
      refine (List.sum_le_length_nsmul _ _ fun value hvalue => ?_).trans_eq
        (by rw [List.length_map, nsmul_eq_mul])
      obtain ⟨input, _, rfl⟩ := List.mem_map.mp hvalue
      exact probEvent_subtrees_cached_le parameter output input
    _ ≤ ((D + 1 : ℕ) : ℝ≥0∞) * digestInverse := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      gcongr

end Xmss.Checksum.HiddenSibling

namespace Xmss.Checksum.HiddenSibling

/-! ## The game -/

/-- The adversary from the empty cache. -/
noncomputable def idealRun (adversary : Adversary) (publicKey : PublicKey) :
    ProbComp (Forgery × QueryCache HashSpec) :=
  (simulateQ romImpl (forwardPhase adversary publicKey)).run ∅

theorem adversaryPhase_le_ideal (adversary : Adversary) (hno : NoSignQueries adversary)
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec) :
    Pr{let prefixResult ← ((simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run
        keyResult.2)}[HiddenSiblingGuessed keyResult.2 keyResult.1.2 prefixResult.1.1] ≤
      Pr{let result ← idealRun adversary keyResult.1.1}[HiddenSiblingGuessed keyResult.2 keyResult.1.2 result.1 ∨
          HitsCache keyResult.2 result.2] := by
  rw [adversaryPhase_eq_of_noSign adversary hno, simulateQ_map, StateT.run_map, prEvent_map]
  exact probEvent_run_le_empty (forwardPhase adversary keyResult.1.1) keyResult.2
    (HiddenSiblingGuessed keyResult.2 keyResult.1.2)

theorem idealRun_inputs (adversary : Adversary) (D : ℕ) (hD : Direct.IsDirectQueryBound adversary D)
    (publicKey : PublicKey) (result : Forgery × QueryCache HashSpec)
    (hresult : result ∈ support (idealRun adversary publicKey)) :
    ∃ inputs : List HashInput, inputs.length ≤ D ∧
      ∀ input, result.2 input ≠ none → input ∈ inputs := by
  obtain ⟨inputs, hlength, hcover⟩ := exists_list_of_isQueryBoundP _ D
    (forwardPhase_isQueryBoundP adversary D hD publicKey) ∅ result hresult
  exact ⟨inputs, hlength, fun input hinput =>
    (hcover input hinput).resolve_left fun hempty => hempty rfl⟩

/-- An adversary without signing requests and with `D` direct hash queries forges the honest top
sibling with probability at most `(D + 1) / 2^128`. -/
theorem hiddenSibling_le (adversary : Adversary) (D : ℕ)
    (hD : Direct.IsDirectQueryBound adversary D) (hno : NoSignQueries adversary) :
    ∑' keyResult, Pr{let x ← (simulateQ romImpl Keygen.keygen).run ∅}[x = keyResult] *
      Pr{let prefixResult ← ((simulateQ romImpl (Deciding.adversaryPhase adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2)}[HiddenSiblingGuessed keyResult.2 keyResult.1.2 prefixResult.1.1] ≤
      ((D + 1 : ℕ) : ℝ≥0∞) * digestInverse := by
  let event : (PublicKey × Generic.SecretKey) × QueryCache HashSpec →
      Forgery × QueryCache HashSpec → Prop := fun keyResult result =>
    HiddenSiblingGuessed keyResult.2 keyResult.1.2 result.1 ∨ HitsCache keyResult.2 result.2
  calc
    _ ≤ ∑' keyResult, Pr{let x ← (simulateQ romImpl Keygen.keygen).run ∅}[x = keyResult] *
          Pr{let x ← idealRun adversary keyResult.1.1}[(event keyResult) x] :=
      tsum_le_tsum fun keyResult =>
        mul_le_mul' le_rfl (adversaryPhase_le_ideal adversary hno keyResult)
    _ = Pr{let joint ← ((simulateQ romImpl Keygen.keygen).run ∅ >>= fun keyResult =>
            (fun result => (keyResult, result)) <$> idealRun adversary keyResult.1.1)}[event joint.1 joint.2] := by
      rw [OracleComp.prEvent_bind_eq_tsum]
      refine tsum_congr fun keyResult => ?_
      rw [prEvent_map]
    _ ≤ ((D + 1 : ℕ) : ℝ≥0∞) * digestInverse := by
      rw [keygen_run_eq]
      simp only [bind_assoc, pure_bind]
      rw [OracleComp.prEvent_bind_eq_tsum]
      refine tsum_probOutput_mul_le_of_mem_support _ _ _ fun parameter _ => ?_
      -- The parameter fixed: resample the root and swap it with the adversary's run.
      let keyOf : (LeafIndex → ChainIndex → Digest) → Digest × QueryCache HashSpec →
          (PublicKey × Generic.SecretKey) × QueryCache HashSpec := fun secret tree =>
        ((⟨tree.1, parameter⟩, Generic.SecretKey.withoutPrecomputation parameter secret), tree.2)
      let observed : ProbComp (Digest × (Forgery × QueryCache HashSpec)) := do
        let output ← $ᵗ Digest
        let result ← idealRun adversary ⟨output, parameter⟩
        pure (output, result)
      let finish : ((LeafIndex → ChainIndex → Digest) ×
          (Digest × QueryCache HashSpec) × (Digest × QueryCache HashSpec)) →
          Digest × (Forgery × QueryCache HashSpec) →
          ((PublicKey × Generic.SecretKey) × QueryCache HashSpec) × (Forgery × QueryCache HashSpec) :=
        fun sample seen =>
          (keyOf sample.1 (seen.1, splitCache parameter sample seen.1), seen.2)
      have hsplit :
          (Keygen.sampleSecret >>= fun secret =>
            (simulateQ randomOracle
              (Generic.Merkle.treeNode parameter secret treeHeight Generic.Merkle.rootNode :
                OracleComp HashSpec Digest)).run ∅ >>= fun tree =>
              (fun result => (keyOf secret tree, result)) <$>
                idealRun adversary (keyOf secret tree).1.1) =ᵈ
          (subtrees parameter >>= fun sample => observed >>= fun seen =>
            pure (finish sample seen)) := by
        have hkeygen : (Keygen.sampleSecret >>= fun secret =>
            (simulateQ randomOracle
              (Generic.Merkle.treeNode parameter secret treeHeight Generic.Merkle.rootNode :
                OracleComp HashSpec Digest)).run ∅ >>= fun tree =>
              (fun result => (keyOf secret tree, result)) <$>
                idealRun adversary (keyOf secret tree).1.1) =
            keygenTree parameter >>= fun sampled =>
              (fun result => (keyOf sampled.1 sampled.2, result)) <$>
                idealRun adversary ⟨sampled.2.1, parameter⟩ := by
          simp only [keygenTree, bind_assoc, pure_bind]
          rfl
        rw [hkeygen]
        refine ((evalDistEq_keygenTree_split parameter).bind_left _).trans ?_
        simp only [observed, finish, keyOf, bind_assoc, map_eq_bind_pure_comp, pure_bind,
          Function.comp_apply]
        exact EvalDistEq.rfl
      rw [hsplit.prEvent_eq (fun joint => event joint.1 joint.2),
        (OracleComp.EvalDistEq.bind_bind_swap (subtrees parameter) observed fun sample seen =>
          (pure (finish sample seen) : ProbComp _)).prEvent_eq (fun joint => event joint.1 joint.2),
        OracleComp.prEvent_bind_eq_tsum]
      refine tsum_probOutput_mul_le_of_mem_support _ _ _ fun seen hseen => ?_
      have hresult : seen.2 ∈ support (idealRun adversary ⟨seen.1, parameter⟩) := by
        simp only [observed, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
          exists_prop] at hseen
        obtain ⟨output, _, result, hresult, rfl⟩ := hseen
        exact hresult
      rw [bind_pure_comp, prEvent_map]
      exact probEvent_subtrees_ideal_le parameter seen.1 seen.2.1 seen.2.2 D
        (idealRun_inputs adversary D hD _ seen.2 hresult)

end Xmss.Checksum.HiddenSibling
