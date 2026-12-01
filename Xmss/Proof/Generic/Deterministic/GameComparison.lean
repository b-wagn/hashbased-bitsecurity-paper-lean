import Xmss.Proof.Generic.Seeded.BudgetTransfer
import Xmss.Proof.Generic.Deterministic.GameExpansion

open OracleComp OracleSpec ENNReal

namespace Xmss.Generic.Seeded

variable [Code]

abbrev SigningMaterial := Digest × ChainSecrets × RandomizerOutputs

noncomputable def drawSigningMaterial : ProbComp SigningMaterial := do
  let parameterOutput ← $ᵗ Digest
  let outputs ← ($ᵗ ChainSecrets)
  let randomizers ← sampleRandomizerOutputs
  return (parameterOutput, outputs, randomizers)

noncomputable def independentTableGame (adversary : Adversary) : ProbComp Bool := do
  let material ← drawSigningMaterial
  (simulateQ romImpl (tableGameAfterSecrets adversary (material.1) (material.2.1) material.2.2)).run' ∅

theorem evalDistEq_programmedDeterministicGame_seed_last (adversary : Adversary) :
    programmedDeterministicGame adversary =ᵈ (do
      let material ← drawSigningMaterial
      let seed ← sampleMasterSeed
      (simulateQ romImpl (tableGameAfterSecrets adversary (material.1) (material.2.1) material.2.2)).run'
        (signingDerivationCache seed material.1 material.2.1 material.2.2) : ProbComp Bool) := by
  have heq : programmedDeterministicGame adversary = (do
      let seed ← sampleMasterSeed
      let material ← drawSigningMaterial
      (simulateQ romImpl (tableGameAfterSecrets adversary (material.1) (material.2.1) material.2.2)).run'
        (signingDerivationCache seed material.1 material.2.1 material.2.2)) := by
    simp only [programmedDeterministicGame, drawSigningMaterial, bind_assoc, pure_bind]
  rw [heq]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

end Xmss.Generic.Seeded
