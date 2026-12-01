import Xmss.Proof.TargetSum.EUFCMA.SeededTable
import Xmss.Proof.Generic.Deterministic.MemoTable
import Xmss.Proof.Generic.Deterministic.RequestSampling
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! Memoizing repeated signing inputs preserves standard winning executions.
The standard freshness predicate is monotone when the forwarded log is shortened. -/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA.Seeded
open Xmss.EUFCMA

open Xmss.Generic.Seeded DeterministicSigning

def transcriptWin (forgery : Forgery) (log : QueryLog SigningSpec) (verified : Bool) : Bool :=
  decide (Unforgeability.SigningTranscript.Valid log ∧ ¬Unforgeability.SigningTranscript.ContainsRequest log forgery) && verified

theorem transcriptWin_mono (forgery : Forgery) (original forwarded : QueryLog SigningSpec)
    (h : forwarded.Sublist original) (verified : Bool) (hwin : transcriptWin forgery original verified = true) :
    transcriptWin forgery forwarded verified = true := by
  simp only [transcriptWin, Bool.and_eq_true, decide_eq_true_eq] at hwin ⊢
  refine ⟨⟨List.Nodup.sublist (h.map _) hwin.1.1, ?_⟩, hwin.2⟩
  rintro ⟨entry, hentry, heq⟩
  exact hwin.1.2 ⟨entry, h.subset hentry, heq⟩

noncomputable def finishGame (publicKey : PublicKey) (result : Forgery × QueryLog SigningSpec) :
    OracleComp OracleWorld Bool := do
  let verified ← liftM (Generic.Verify.verify publicKey result.1.epoch result.1.message result.1.signature : OracleComp HashSpec Bool)
  return transcriptWin result.1 result.2 verified

noncomputable def sourceGame (publicKey : PublicKey) (adversary : Adversary) :
    OracleComp (OracleWorld + SigningSpec) Bool :=
  DeterministicSigning.withRequestLog (adversary.main publicKey) >>= fun result => DeterministicSigning.baseLift (finishGame publicKey result)

noncomputable def transcriptReduction (publicKey : PublicKey) (adversary : Adversary) :
    OracleComp (OracleWorld + SigningSpec) (Bool × Bool) := do
  let result ← DeterministicSigning.withRequestLog (DeterministicSigning.memoize (DeterministicSigning.withRequestLog (adversary.main publicKey)) ∅)
  let verified ← DeterministicSigning.baseLift (liftM
    (Generic.Verify.verify publicKey result.1.1.epoch result.1.1.message result.1.1.signature : OracleComp HashSpec Bool) :
      OracleComp OracleWorld Bool)
  return (transcriptWin result.1.1 result.1.2 verified, transcriptWin result.1.1 result.2 verified)

theorem runSigning_sourceGame (randomizers : Seeded.RandomizerOutputs) (secretKey : Generic.SecretKey)
    (publicKey : PublicKey) (adversary : Adversary) :
    Seeded.runSigning (fun (request : SignRequest) => Seeded.tableSign randomizers secretKey request.epoch request.message) (sourceGame publicKey adversary) =
      EUFCMA.gameRest (Seeded.tableScheme randomizers) adversary publicKey secretKey := by
  simp only [sourceGame, Seeded.runSigning, simulateQ_bind, DeterministicSigning.simulateQ_baseLift, simulateQ_ofLift_eq_self]
  rw [show simulateQ (QueryImpl.ofLift OracleWorld (OracleComp OracleWorld) +
      (⟨fun (request : SignRequest) => liftM (Seeded.tableSign randomizers secretKey request.epoch request.message : OracleComp HashSpec (Option Generic.Signature))⟩ :
        QueryImpl SigningSpec (OracleComp OracleWorld)))
      (DeterministicSigning.withRequestLog (adversary.main publicKey)) =
        Seeded.loggedRun (fun (request : SignRequest) => liftM (Seeded.tableSign randomizers secretKey request.epoch request.message : OracleComp HashSpec (Option Generic.Signature)))
          (adversary.main publicKey) from Seeded.runSigning_withRequestLog _ _]
  unfold Seeded.loggedRun EUFCMA.gameRest finishGame transcriptWin
  rfl

theorem fst_transcriptReduction (publicKey : PublicKey) (adversary : Adversary) :
    Prod.fst <$> transcriptReduction publicKey adversary = DeterministicSigning.memoize (sourceGame publicKey adversary) ∅ := by
  unfold transcriptReduction sourceGame
  rw [DeterministicSigning.memoize_baseLift_bind]
  conv_rhs => rw [← DeterministicSigning.fst_withRequestLog (DeterministicSigning.memoize (DeterministicSigning.withRequestLog (adversary.main publicKey)) ∅)]
  simp only [map_bind, bind_map_left, map_pure, finishGame, DeterministicSigning.baseLift, simulateQ_bind, simulateQ_pure]

theorem snd_transcriptReduction (publicKey : PublicKey) (adversary : Adversary) :
    Prod.snd <$> transcriptReduction publicKey adversary = sourceGame publicKey (Seeded.memoAdversary adversary) := by
  unfold transcriptReduction sourceGame Seeded.memoAdversary
  rw [← DeterministicSigning.withRequestLog_memoize_forget (adversary.main publicKey) ∅]
  simp only [map_bind, bind_map_left, map_pure, finishGame, DeterministicSigning.baseLift, simulateQ_bind, simulateQ_pure]

theorem transcriptReduction_win (publicKey : PublicKey) (adversary : Adversary)
    (result : Bool × Bool) (hresult : result ∈ support (transcriptReduction publicKey adversary)) :
    result.1 = true → result.2 = true := by
  simp only [transcriptReduction, mem_support_bind_iff, mem_support_pure_iff] at hresult
  obtain ⟨logs, hlogs, verified, _, rfl⟩ := hresult
  exact transcriptWin_mono _ _ _ (DeterministicSigning.memoize_log_sublist _ ∅ logs hlogs) verified

theorem prob_sourceGame_le_memo (sign : SignRequest → OracleComp HashSpec (Option Generic.Signature))
    (publicKey : PublicKey) (adversary : Adversary) (cache : QueryCache HashSpec) :
    Pr{let x ← Seeded.evaluateSource sign (sourceGame publicKey adversary) cache}[x = true] ≤
      Pr{let x ← Seeded.evaluateSource sign (sourceGame publicKey (Seeded.memoAdversary adversary)) cache}[x = true] := by
  unfold Seeded.evaluateSource
  rw [(Seeded.evalDistEq_runSigning_memoize sign (sourceGame publicKey adversary) cache).prEvent_eq
    (· = true)]
  change Pr{let x ← Seeded.evaluateSource sign (DeterministicSigning.memoize (sourceGame publicKey adversary) ∅) cache}[x = true] ≤
    Pr{let x ← Seeded.evaluateSource sign (sourceGame publicKey (Seeded.memoAdversary adversary)) cache}[x = true]
  rw [← fst_transcriptReduction, ← snd_transcriptReduction, Seeded.evaluateSource_map, Seeded.evaluateSource_map]
  simp only [prEvent_map]
  refine prEvent_mono_of_support _ _ _ ?_
  intro result hresult hwin
  exact transcriptReduction_win publicKey adversary result (Seeded.evaluateSource_support sign _ cache hresult) hwin

theorem prob_tableGameAfterSecrets_le_memo (adversary : Adversary) (parameter : PublicParameter)
    (outputs : Seeded.ChainSecrets) (randomizers : Seeded.RandomizerOutputs) (cache : QueryCache HashSpec) :
    Pr{let x ← (simulateQ romImpl (tableGameAfterSecrets adversary parameter outputs randomizers)).run' cache}[x = true] ≤
      Pr{let x ← (simulateQ romImpl (tableGameAfterSecrets (Seeded.memoAdversary adversary) parameter outputs randomizers)).run' cache}[x = true] := by
  unfold tableGameAfterSecrets
  rw [Seeded.run'_lift_hash_bind, Seeded.run'_lift_hash_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun result => ?_
  rw [← runSigning_sourceGame, ← runSigning_sourceGame]
  exact prob_sourceGame_le_memo _ _ _ _

theorem prob_independentTableGame_le_memo (adversary : Adversary) :
    Pr{let x ← independentTableGame adversary}[x = true] ≤ Pr{let x ← independentTableGame (Seeded.memoAdversary adversary)}[x = true] := by
  unfold independentTableGame
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun material => ?_
  exact prob_tableGameAfterSecrets_le_memo _ _ _ _ ∅

theorem freshRequests_sourceGame_memo (publicKey : PublicKey) (adversary : Adversary) :
    DeterministicSigning.FreshRequests ∅ (sourceGame publicKey (Seeded.memoAdversary adversary)) := by
  have h : DeterministicSigning.FreshRequests ∅ (DeterministicSigning.memoize (adversary.main publicKey) ∅) := by
    simpa only [QueryCache.empty_apply, ne_eq, not_true_eq_false, Set.ofPred_false] using
      DeterministicSigning.freshRequests_memoize (adversary.main publicKey) ∅
  unfold sourceGame Seeded.memoAdversary
  apply h.withRequestLog.bind
  intro result used
  rw [← bind_pure (DeterministicSigning.baseLift (finishGame publicKey result))]
  exact DeterministicSigning.freshRequests_base_bind used (finishGame publicKey result) _ (fun value => .pure value)

/-- info: 'Xmss.TargetSum.EUFCMA.Seeded.prob_independentTableGame_le_memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_independentTableGame_le_memo

end Xmss.TargetSum.EUFCMA.Seeded
