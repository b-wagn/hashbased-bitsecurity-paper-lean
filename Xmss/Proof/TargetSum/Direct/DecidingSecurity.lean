import Xmss.Proof.Generic.Direct.DecidingFirstLaneBridge
import Xmss.Proof.Generic.Direct.DecidingFirstLane
import Xmss.Proof.Generic.Direct.Bridge
import Xmss.Proof.Generic.Direct.SeedGuessing
import Xmss.Proof.TargetSum.Direct.CollisionLoss
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! The completed 122-bit direct-query security proof. -/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.TargetSum.Direct

noncomputable def decidingPrefixLoss (D : ℕ) : ℝ≥0∞ :=
  ((D + 2 : ℕ) : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) +
    (((D + 1 + 2 ^ 86 : ℕ) : ℝ≥0∞) * ((D + 1 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
      ((D + 50 : ℕ) : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)) +
    D / ((2 ^ 256 : ℕ) : ℝ≥0∞)

theorem seeded_forgeAdvantage_le_decidingPrefixLoss (adversary : Adversary) (D : ℕ)
    (hD : Direct.IsDirectQueryBound adversary D) (hsmall : D + 2 ≤ 2 ^ 127) :
    forgeAdvantage Seeded.scheme adversary ≤ decidingPrefixLoss D := by
  let memo := Seeded.memoAdversary adversary
  let queried := Direct.withForgedEncodingQuery memo
  have hmemo := Seeded.memoAdversary_isDirectQueryBound adversary D hD
  have hqueried := Direct.withForgedEncodingQuery_isDirectQueryBound memo D hmemo
  apply (Seeded.forgeAdvantage_deterministic_le_reference_direct adversary D hD).trans
  rw [← Direct.forgeAdvantage_withForgedEncodingQuery memo]
  unfold decidingPrefixLoss
  apply add_le_add _ le_rfl
  apply (Deciding.forgeAdvantage_le_deciding_lanes queried).trans
  apply add_le_add
    (Deciding.decidingFirstLane_withForgedEncodingQuery_probability_le memo D hmemo)
  apply add_le_add
  · exact winningEncodingPrehit_probability_le_direct_collision queried (D + 1) hqueried
      (by omega)
  · exact Deciding.decidingSecondLane_probability_le_direct queried (D + 1) hqueried

theorem decidingPrefixLoss_le_122 (D : ℕ) (hD : 1 ≤ D) (hsmall : D + 2 ≤ 2 ^ 127) :
    decidingPrefixLoss D ≤ (D : ℝ≥0∞) / ((2 ^ 122 : ℕ) : ℝ≥0∞) := by
  unfold decidingPrefixLoss
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, Nat.cast_add]
  simp only [digestBits, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  -- Name the powers of two so that no arithmetic unfolds the huge literals.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ 122 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ 86 := ⟨_, rfl⟩
  have h128 : (2 : ℝ) ^ 128 = 64 * t := by rw [ht]; norm_num
  have h256 : (2 : ℝ) ^ 256 = 4096 * t ^ 2 := by rw [ht]; norm_num
  have hut : u ≤ t := by rw [hu, ht]; norm_num
  have ht1 : 1 ≤ t := by rw [ht]; norm_num
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hsmall' : (D : ℝ) + 2 ≤ 32 * t := by
    have h127 : (2 : ℝ) ^ 127 = 32 * t := by rw [ht]; norm_num
    rw [← h127]; exact_mod_cast hsmall
  rw [h128, h256, ← hu, ← ht]
  clear ht hu h128 h256 hsmall
  have ht0 : 0 < t := by linarith
  have hsq : ((D : ℝ) + 1) * (D + 1) ≤ (D + 1) * (32 * t) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hun : u * (D + 1) ≤ t * (D + 1) := mul_le_mul_of_nonneg_right hut (by linarith)
  have htD : t * 1 ≤ t * D := mul_le_mul_of_nonneg_left hD' ht0.le
  have hDt : 1 * (D : ℝ) ≤ t * D := mul_le_mul_of_nonneg_right ht1 (by linarith)
  calc
    _ = (64 * t * (2 * D + 52) + (D + 1 + u) * (D + 1) + D) / (4096 * t ^ 2) := by
      field_simp; ring
    _ ≤ 4096 * t * D / (4096 * t ^ 2) := by gcongr; nlinarith
    _ = D / t := by field_simp

/-- XMSS has 122 bits of classical security when only direct hash queries are charged. -/
theorem sufCmaDirect_122 : SUFCMA.notionDirect.HasClassicalSecurityBits Generic.xmss 122 := by
  apply AdversaryBridge.sufCmaDirect_of_isDirectQueryBound
  intro adversary D hD hbound
  by_cases hlarge : 2 ^ 127 ≤ D + 2
  · calc
      _ ≤ 1 := (prEvent_le_one _)
      _ = ((2 ^ 122 : ℕ) : ℝ≥0∞) / ((2 ^ 122 : ℕ) : ℝ≥0∞) :=
        (ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)).symm
      _ ≤ _ := ENNReal.div_le_div (by exact_mod_cast (show 2 ^ 122 ≤ D by omega)) le_rfl
  · exact (seeded_forgeAdvantage_le_decidingPrefixLoss adversary D hbound (by omega)).trans
      (decidingPrefixLoss_le_122 D hD (by omega))

end Xmss.TargetSum.Direct
