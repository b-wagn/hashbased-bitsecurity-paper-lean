import Xmss.Proof.TargetSum.EUFCMA.ReplayAdversary
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! The logged standard game realizes the replay/fallback reference experiment. -/

open OracleComp OracleSpec ENNReal

namespace Xmss.TargetSum.EUFCMA
open Xmss.EUFCMA

open Hashing Wots Merkle Verify Keygen Signing Attack

theorem replayAfterSigning_verification_eq (publicKey : PublicKey) (original : Generic.Signature)
    (cache : QueryCache HashSpec) :
    (simulateQ Generic.romImpl (do
      let forgery ← replayAfterSigning publicKey (some original)
      Generic.precomputedScheme.verify publicKey forgery.epoch forgery.message forgery.signature)).run' cache =
      replayFallbackExperiment publicKey replayRequest.epoch replayCandidate replayFallbackMessage original cache := by
  unfold replayAfterSigning replayFallbackExperiment
  simp only [Option.getD_some, bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query,
    StateT.run'_bind']
  apply bind_congr
  rintro ⟨output, finalCache⟩
  rw [show Generic.precomputedScheme.verify publicKey replayRequest.epoch (replaySelectedMessage output) original =
    liftM (Generic.Verify.verify publicKey replayRequest.epoch (replaySelectedMessage output) original :
      OracleComp HashSpec Bool) from rfl, simulateQ_rom_liftHash, StateT.run'_eq, map_eq_bind_pure_comp]
  rfl

theorem signedReplayFallbackExperiment_le_gameRest
    (keyResult : (PublicKey × Generic.SecretKey) × QueryCache HashSpec) :
    Pr{let x ← signedReplayFallbackExperiment keyResult replayRequest replayCandidate replayFallbackMessage}[x = true] ≤
      Pr{let x ← ((simulateQ Generic.romImpl
        (gameRest Generic.precomputedScheme replayAdversary keyResult.1.1 keyResult.1.2)).run' keyResult.2)}[x = true] := by
  unfold signedReplayFallbackExperiment
  rw [replay_gameRest, world_run'_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun result => ?_
  obtain ⟨answer, signCache⟩ := result
  cases answer with
  | none => simp
  | some original => rw [replayAfterSigning_verification_eq]

theorem replay_reference_advantage_lower :
    (131071 / 131072 : ℝ≥0∞) * replayFallbackRate ≤ forgeAdvantage Generic.precomputedScheme replayAdversary := by
  unfold forgeAdvantage gameCore
  rw [world_run'_bind]
  exact le_prEvent_bind_of_forall_le_of_support _ (OracleComp.prEvent_true_eq_one _) _ _
    fun keyResult hkey => (signedReplayFallbackExperiment_lower keyResult hkey replayRequest
      replayCandidate replayFallbackMessage (by decide) (by decide) (by decide)).trans
        (signedReplayFallbackExperiment_le_gameRest keyResult)

theorem replay_reference_advantage_exceeds_127 :
    ((2 ^ 127 : ℕ) : ℝ≥0∞)⁻¹ < forgeAdvantage Generic.precomputedScheme replayAdversary :=
  signedReplayFallbackRate_gt_127.trans_le replay_reference_advantage_lower

theorem replay_advantage_eq_strong {Key : Type} (scheme : Generic.Scheme Key) :
    forgeAdvantage scheme replayAdversary = Generic.forgeAdvantage scheme replayAdversary := by
  unfold forgeAdvantage Generic.forgeAdvantage gameCore Generic.gameCore
  congr 4
  refine bind_congr fun ⟨publicKey, secretKey⟩ => ?_
  exact (replay_strong_gameRest scheme publicKey secretKey).symm

/-- info: 'Xmss.TargetSum.EUFCMA.replay_reference_advantage_exceeds_127' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_reference_advantage_exceeds_127

end Xmss.TargetSum.EUFCMA
