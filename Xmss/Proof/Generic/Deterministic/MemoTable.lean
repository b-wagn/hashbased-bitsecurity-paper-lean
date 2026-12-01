import Xmss.Proof.Generic.Deterministic.MemoGame
import Xmss.Proof.Generic.Deterministic.GameComparison

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

theorem prob_tableGameAfterSecrets_le_memo (adversary : Adversary) (parameter : PublicParameter)
    (outputs : ChainSecrets) (randomizers : RandomizerOutputs) (cache : QueryCache HashSpec) :
    Pr{let x ← (simulateQ romImpl (tableGameAfterSecrets adversary parameter outputs randomizers)).run' cache}[x = true] ≤
      Pr{let x ← (simulateQ romImpl (tableGameAfterSecrets (memoAdversary adversary) parameter outputs randomizers)).run' cache}[x = true] := by
  unfold tableGameAfterSecrets
  rw [run'_lift_hash_bind, run'_lift_hash_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun result => ?_
  rw [← runSigning_sourceGame, ← runSigning_sourceGame]
  exact prob_sourceGame_le_memo _ _ _ _

theorem prob_independentTableGame_le_memo (adversary : Adversary) :
    Pr{let x ← independentTableGame adversary}[x = true] ≤ Pr{let x ← independentTableGame (memoAdversary adversary)}[x = true] := by
  unfold independentTableGame
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun material => ?_
  exact prob_tableGameAfterSecrets_le_memo _ _ _ _ ∅

end Xmss.Generic.Seeded
