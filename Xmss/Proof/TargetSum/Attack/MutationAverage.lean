import Xmss.Proof.Generic.Attack.MutationVerification
import Xmss.Proof.Generic.Attack.ChainMutation
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! Averaging over chains and signing outcomes in the reference mutation experiment. -/

open OracleComp OracleSpec ENNReal
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1000

open Xmss.Generic

namespace Xmss.TargetSum.Attack


theorem sum_mutatedChainWork_sub_one (encoding : Encoding) (hvalid : TargetSum.Valid encoding) :
    (∑ chain, (48 - (encoding chain).val - 1)) = 1174 := by
  have heq : ∀ chain, 48 - (encoding chain).val - 1 = 47 - (encoding chain).val := by
    intro chain
    omega
  simp_rw [heq]
  rw [Finset.sum_tsub_distrib Finset.univ]
  · have hsum : ∑ chain, (encoding chain).val = targetSum := hvalid
    rw [hsum]
    norm_num [numChains, targetSum]
  · intro chain _
    have hbound := (encoding chain).isLt
    norm_num [chainLength, winternitzBits] at hbound
    omega

/-- The chain is chosen uniformly, without a hash query to learn the encoding. -/
theorem sum_pathMutationProbability_lower (encoding : Encoding) (hvalid : TargetSum.Valid encoding) :
    1174 / ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≤
      ∑ chain, Attack.pathMutationProbability (48 - (encoding chain).val) := by
  calc
    _ = (∑ chain, ((48 - (encoding chain).val - 1 : ℕ) : ℝ≥0∞)) /
        ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_sum, sum_mutatedChainWork_sub_one encoding hvalid]
      norm_num
    _ = ∑ chain, ((48 - (encoding chain).val - 1 : ℕ) : ℝ≥0∞) /
        ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun chain _ => Attack.pathMutationProbability_lower _ (Nat.sub_le _ _)

open Hashing Wots Merkle Verify Keygen Signing

local instance : Nonempty ChainIndex := ⟨⟨0, by decide⟩⟩
noncomputable local instance : SampleableType ChainIndex := SampleableType.ofFintype ChainIndex

noncomputable def uniformChainVerification (publicKey : PublicKey) (request : SignRequest)
    (signature : Generic.Signature) (cache : QueryCache HashSpec) : ProbComp Bool := do
  let chain ← $ᵗ ChainIndex
  let result ← Attack.randomMutationVerification publicKey request.epoch request.message signature chain cache
  return decide (result.1 ≠ signature.chainValue chain ∧ result.2.1 = true)

theorem uniformChainVerification_probability
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅))
    (request : SignRequest) (signature : Generic.Signature) (finalCache : QueryCache HashSpec)
    (hsign : (some signature, finalCache) ∈ support ((simulateQ romImpl
      (Signing.precomputedCappedSign keyResult.1.2 request.epoch request.message)).run keyResult.2)) :
    ∃ encoding, Code.Valid encoding ∧
      Pr{let x ← uniformChainVerification keyResult.1.1 request signature finalCache}[x = true] =
        (∑ chain, Attack.pathMutationProbability (48 - (encoding chain).val)) / numChains := by
  obtain ⟨encoding, hdecode, hprob⟩ := Attack.mutationVerification_probability_after_successful_signing
    keyResult hkey request signature finalCache hsign
  refine ⟨encoding, Code.decodeDigest_valid
    (CacheView.decodeDigest_of_decodedEncoding hdecode), ?_⟩
  unfold uniformChainVerification
  rw [← probEvent_eq_eq_probOutput, OracleComp.prEvent_bind_eq_tsum]
  simp only [bind_pure_comp, prEvent_map, Function.comp_def, decide_eq_true_eq,
    hprob, probOutput_uniformSample, Fintype.card_fin]
  rw [tsum_fintype, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_comm, code_numChains]

theorem uniformChainVerification_lower
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅))
    (request : SignRequest) (signature : Generic.Signature) (finalCache : QueryCache HashSpec)
    (hsign : (some signature, finalCache) ∈ support ((simulateQ romImpl
      (Signing.precomputedCappedSign keyResult.1.2 request.epoch request.message)).run keyResult.2)) :
    (1174 / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) / numChains ≤
      Pr{let x ← uniformChainVerification keyResult.1.1 request signature finalCache}[x = true] := by
  obtain ⟨encoding, hvalid, heq⟩ := uniformChainVerification_probability keyResult hkey
    request signature finalCache hsign
  rw [heq]
  exact ENNReal.div_le_div_right (sum_pathMutationProbability_lower encoding hvalid) _

/-- Reject a failed signing attempt; on success choose and replace a chain uniformly. -/
noncomputable def signedMutationExperiment
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec) (request : SignRequest) : ProbComp Bool := do
  let result ← (simulateQ romImpl
    (Signing.precomputedCappedSign keyResult.1.2 request.epoch request.message)).run keyResult.2
  match result.1 with
  | none => pure false
  | some signature => uniformChainVerification keyResult.1.1 request signature result.2

theorem signedMutationExperiment_probability_lower
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅))
    (request : SignRequest) :
    (31 / 32 : ℝ≥0∞) * ((1174 / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) / numChains) ≤
      Pr{let x ← signedMutationExperiment keyResult request}[x = true] := by
  classical
  let lower : ℝ≥0∞ := (1174 / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) / numChains
  let signing := (simulateQ romImpl
    (Signing.precomputedCappedSign keyResult.1.2 request.epoch request.message)).run keyResult.2
  calc
    _ ≤ Pr{let result ← signing}[result.1 ≠ none] * lower := by
      exact mul_le_mul_left (le_of_lt (Signing.precomputedCappedSign_success_after_keygen keyResult hkey
        request.epoch request.message)) lower
    _ ≤ _ := by
      rw [OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
      unfold signedMutationExperiment
      rw [OracleComp.prEvent_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum
      rintro ⟨answer, finalCache⟩
      by_cases hmem : (answer, finalCache) ∈ support signing
      · cases answer with
        | none => simp
        | some signature =>
            simp only [ne_eq, Option.some_ne_none, not_false_eq_true, if_true]
            exact mul_le_mul_right (uniformChainVerification_lower keyResult hkey request signature finalCache hmem) _
      · have hzero := (prEvent_eq_zero_of_not_mem_support _) hmem
        change _ ≤ Pr{let x ← signing}[x = (answer, finalCache)] * _
        rw [hzero]
        simp

end Xmss.TargetSum.Attack
