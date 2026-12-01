import Xmss.Proof.Generic.EncodingRejectionProbability
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! A sharper signing-success estimate for the one-query standard-forgery
analysis. This includes collisions among the signer's randomizers. -/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA
open Xmss.EUFCMA

theorem capped_rejection_bound_lt_one_over_131072 :
    (1 - TargetSum.acceptanceProbability) ^ signingAttemptLimit +
      (signingAttemptLimit : ℝ≥0∞) * signingAttemptLimit *
        ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ < 1 / 131072 := by
  have hpow : (1 - TargetSum.acceptanceProbability) ^ signingAttemptLimit ≤
      1 / (1 + (signingAttemptLimit : ℝ≥0∞) * (1 / ((2 ^ 15 : ℕ) : ℝ≥0∞))) :=
    (pow_le_pow_left' (tsub_le_tsub_left TargetSum.acceptanceProbability_lower.le 1) signingAttemptLimit).trans
      (Code.rejection_power_le _ (by norm_num) _)
  apply lt_of_le_of_lt (add_le_add hpow le_rfl)
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [signingAttemptLimit, digestBits, ENNReal.toReal_div, ENNReal.toReal_mul]

theorem signing_failure_lt_one_over_131072
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅))
    (leafIndex : LeafIndex) (message : Message) :
    Pr{let result ← ((simulateQ romImpl (Signing.precomputedCappedSign keyResult.1.2 leafIndex message)).run
        keyResult.2)}[result.1 = none] < 1 / 131072 := by
  rw [Signing.precomputedCappedSign]
  have hbound := Signing.precomputedSignBoundedAttempts_failure_le
    Code.signingAttemptLimit keyResult.1.2
    leafIndex message keyResult.2 0 (by
      rw [Keygen.keygen_cachedEncodingInputCount_eq_zero keyResult hkey]
      simp)
  simp only [Nat.cast_zero, zero_add] at hbound
  rw [code_acceptanceProbability] at hbound
  exact hbound.trans_lt capped_rejection_bound_lt_one_over_131072

theorem signing_success_gt_131071_over_131072
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec)
    (hkey : keyResult ∈ support ((simulateQ romImpl precomputedScheme.keygen).run ∅))
    (leafIndex : LeafIndex) (message : Message) :
    131071 / 131072 < Pr{let result ← ((simulateQ romImpl (Signing.precomputedCappedSign keyResult.1.2 leafIndex message)).run
        keyResult.2)}[result.1 ≠ none] := by
  let computation := (simulateQ romImpl
    (Signing.precomputedCappedSign keyResult.1.2 leafIndex message)).run keyResult.2
  have hfailure := signing_failure_lt_one_over_131072 keyResult hkey leafIndex message
  have hsum : Pr{let result ← computation}[result.1 = none] +
      Pr{let result ← computation}[result.1 ≠ none] = 1 := by
    exact (prEvent_add_prEvent_not_eq_prEvent_true computation
      (fun result => result.1 = none)).trans (OracleComp.prEvent_true_eq_one _)
  have hsumReal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _), ENNReal.toReal_one] at hsumReal
  have hfailureReal := (ENNReal.toReal_lt_toReal (prEvent_ne_top _) (by finiteness)).mpr hfailure
  apply (ENNReal.toReal_lt_toReal (by finiteness) (prEvent_ne_top _)).mp
  norm_num [ENNReal.toReal_div] at hfailureReal ⊢
  change (Pr{let result ← computation}[result.1 = none]).toReal < 1 / 131072 at hfailureReal
  change 131071 / 131072 < (Pr{let result ← computation}[result.1 ≠ none]).toReal
  linarith

/-- info: 'Xmss.TargetSum.EUFCMA.signing_success_gt_131071_over_131072' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signing_success_gt_131071_over_131072

end Xmss.TargetSum.EUFCMA
