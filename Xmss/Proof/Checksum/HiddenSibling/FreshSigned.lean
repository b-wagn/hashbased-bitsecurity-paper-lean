import Xmss.Proof.Checksum.HiddenSibling.FreshVerification
import Xmss.Proof.Generic.Direct.SourcePrefixProbability

/-! The fresh, signed branch costs at most `695 / (16 * 2^128)`, with its own probability weight. -/

open OracleComp OracleSpec ENNReal
open Xmss.Generic

set_option backward.isDefEq.respectTransparency false

namespace Xmss.Checksum.HiddenSibling

open Generic.Deciding Generic.CappedExecution

def FreshHonestGuess (sample : SourcePrefixResult × Digest) : Prop :=
  let signed := referenceDigest sample.1.2.2.1.1.1 sample.1.1.secretKey.parameter
    sample.1.2.2.2.toSigningLog sample.1.2.1.epoch
  let chain := freshChain signed sample.2
  SourceFreshSigned sample ∧
    sample.1.1.table (chain, sample.1.2.1.epoch, encode sample.2 chain) =
      sample.1.2.1.signature.chainValue chain

theorem freshHonestGuess_probability_le (adversary : Generic.Adversary)
    (hzero : Direct.IsDirectQueryBound adversary 0) :
    Pr{let x ← sourceSampledPrefixProgram adversary}[FreshHonestGuess x] ≤
      2 * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
        Pr{let x ← sourcePrefixProgram adversary}[FreshSourcePrefix x] := by
  let equalDigest : SourcePrefixResult × Digest → Prop := fun sample =>
    SourceFreshSigned sample ∧ sample.2 = referenceDigest sample.1.2.2.1.1.1
      sample.1.1.secretKey.parameter sample.1.2.2.2.toSigningLog sample.1.2.1.epoch
  calc
    _ ≤ Pr{let sample ← sourceSampledPrefixProgram adversary}[equalDigest sample ∨ SourceFreshGuess sample] := by
      apply prEvent_mono
      intro sample _ hguess
      by_cases heq : sample.2 = referenceDigest sample.1.2.2.1.1.1 sample.1.1.secretKey.parameter
          sample.1.2.2.2.toSigningLog sample.1.2.1.epoch
      · exact Or.inl ⟨hguess.1, heq⟩
      · exact Or.inr ⟨hguess.1, heq, hguess.2⟩
    _ ≤ Pr{let x ← sourceSampledPrefixProgram adversary}[equalDigest x] +
        Pr{let x ← sourceSampledPrefixProgram adversary}[SourceFreshGuess x] := prEvent_or_le _ _ _
    _ ≤ ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
          Pr{let x ← sourceSampledPrefixProgram adversary}[SourceFreshSigned x] +
        ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
          Pr{let x ← sourceSampledPrefixProgram adversary}[SourceFreshSigned x] :=
      add_le_add (sourceFresh_equal_digest_probability adversary).le
        (sourceFreshGuess_probability_le adversary hzero)
    _ = _ := by rw [sourceFreshSigned_marginal]; ring

open Classical in
theorem fresh_signed_verification_probability_le (adversary : Generic.Adversary)
    (hzero : Direct.IsDirectQueryBound adversary 0) :
    (∑' before, Pr{let x ← sourcePrefixProgram adversary}[x = before] *
      (if FreshSourcePrefix before then
        Pr{let result ← sourcePrefixVerification before}[result.1.won = true] else 0)) ≤
      ((695 : ℝ≥0∞) / 16) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
        Pr{let x ← sourcePrefixProgram adversary}[FreshSourcePrefix x] := by
  let pathCost : ℝ≥0∞ := ((663 : ℝ≥0∞) / 16) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)
  have hpointwise (before : SourcePrefixResult)
      (hbefore : before ∈ support (sourcePrefixProgram adversary)) :
      (if FreshSourcePrefix before then
        Pr{let result ← sourcePrefixVerification before}[result.1.won = true] else 0) ≤
      Pr{let x ← (fun digest : Digest => (before, digest)) <$> ($ᵗ Digest)}[FreshHonestGuess x] +
        pathCost * (if FreshSourcePrefix before then 1 else 0) := by
    by_cases hfresh : FreshSourcePrefix before
    · simp only [if_pos hfresh, mul_one]
      obtain ⟨hkey, hprefix⟩ := sourcePrefixProgram_support adversary before hbefore
      let keyResult := Keygen.materializeCachedKeyResult before.1.keyResult
      have hkeygen : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅) :=
        Keygen.oldKeygen_support_materializedPrecomputedKeygen before.1.keyResult
          (trajectoryProgrammedGlobalChainKeygen_support_keyResult before.1 hkey)
      have hphase := sourcePrefixExecution_phase_support adversary before.1 before.2 hprefix
      have hparameter := keygen_publicKey_parameter_eq keyResult hkeygen
      have hstoredParameter : keyResult.1.2.parameter = before.1.secretKey.parameter :=
        Keygen.materializePrecomputation_parameter before.1.cache before.1.secretKey
      let signed := referenceDigest before.2.2.1.1.1 before.1.secretKey.parameter
        before.2.2.2.toSigningLog before.2.1.epoch
      have hbound := fresh_verification_probability_le adversary hzero keyResult hkeygen
        ((before.2.1, before.2.2.2.toSigningLog), before.2.2.1.1.1) hphase
        (by
          change before.2.2.1.1.1 (Direct.forgeryEncodingInput keyResult.1.1 before.2.1) = none
          unfold Direct.forgeryEncodingInput
          rw [hparameter, hstoredParameter]
          exact hfresh.1) signed
      refine hbound.trans (le_of_eq ?_)
      congr 1
      rw [prEvent_map]
      apply probEvent_congr' _ rfl
      intro digest _
      have hle : before.1.cache ≤ before.2.2.1.1.1 :=
        xmssRom_cache_le _ before.1.cache _ hphase
      change before.2.1.signature.chainValue (freshChain signed digest) =
          honestChainValue before.2.2.1.1.1
            (Keygen.materializePrecomputation before.1.cache before.1.secretKey)
            before.2.1.epoch (freshChain signed digest) (encode digest (freshChain signed digest)) ↔
        FreshHonestGuess (before, digest)
      rw [keyView_honestChainValue_eq_table before.1 hkey _ hle]
      change (_ = _) ↔ FreshSourcePrefix before ∧ _ = _
      simp only [hfresh, true_and, eq_comm]
      rfl
    · rw [if_neg hfresh]
      exact zero_le
  calc
    _ ≤ ∑' before, Pr{let x ← sourcePrefixProgram adversary}[x = before] *
        (Pr{let x ← (fun digest : Digest => (before, digest)) <$> ($ᵗ Digest)}[FreshHonestGuess x] +
          pathCost * (if FreshSourcePrefix before then 1 else 0)) := by
      apply ENNReal.tsum_le_tsum
      intro before
      by_cases hbefore : before ∈ support (sourcePrefixProgram adversary)
      · exact mul_le_mul' le_rfl (hpointwise before hbefore)
      · rw [(prEvent_eq_zero_of_not_mem_support _) hbefore, zero_mul, zero_mul]
    _ = Pr{let x ← sourceSampledPrefixProgram adversary}[FreshHonestGuess x] +
        pathCost * Pr{let x ← sourcePrefixProgram adversary}[FreshSourcePrefix x] := by
      simp_rw [mul_add]
      rw [ENNReal.tsum_add]
      congr 1
      · rw [sourceSampledPrefixProgram, OracleComp.prEvent_bind_eq_tsum]
        apply tsum_congr
        intro before
        rw [bind_pure_comp]
      · rw [OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro before
        split_ifs <;> simp [mul_comm]
    _ ≤ 2 * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
          Pr{let x ← sourcePrefixProgram adversary}[FreshSourcePrefix x] +
        pathCost * Pr{let x ← sourcePrefixProgram adversary}[FreshSourcePrefix x] :=
      add_le_add (freshHonestGuess_probability_le adversary hzero) le_rfl
    _ = _ := by
      unfold pathCost
      rw [div_eq_mul_inv]
      have hconstant : (2 : ℝ≥0∞) + 663 / 16 = 695 / 16 := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num [ENNReal.toReal_add, ENNReal.toReal_div]
      calc
        _ = (2 + 663 / 16) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
            Pr{let x ← sourcePrefixProgram adversary}[FreshSourcePrefix x] := by ring
        _ = _ := by rw [hconstant]

end Xmss.Checksum.HiddenSibling
