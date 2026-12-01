import Xmss.Proof.Generic.Seeded.KeygenExpansion
import Xmss.Proof.Generic.Seeded.FiniteTable
import Xmss.Proof.Generic.Seeded.CacheCoupling

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

set_option maxRecDepth 4096

noncomputable def signRequestEquiv : SignRequest ≃ (LeafIndex × Message) where
  toFun request := (request.epoch, request.message)
  invFun pair := ⟨pair.1, pair.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype SignRequest := Fintype.ofEquiv (LeafIndex × Message) signRequestEquiv.symm

abbrev RandomizerPosition := SignRequest × BitVec 32
abbrev RandomizerOutputs := RandomizerPosition → Digest

noncomputable opaque randomizerOutputsSampleableType : SampleableType RandomizerOutputs :=
  SampleableType.ofFintype RandomizerOutputs

noncomputable local instance : SampleableType RandomizerOutputs := randomizerOutputsSampleableType

noncomputable def sampleRandomizerOutputs : ProbComp RandomizerOutputs := $ᵗ RandomizerOutputs

def randomizerInputs (parameter : PublicParameter) (seed : MasterSeed) (position : RandomizerPosition) : HashInput :=
  randomizerHashInput parameter seed position.1.epoch position.1.message position.2

omit [Code] in
theorem randomizerInputs_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (randomizerInputs parameter seed) := by
  intro left right h
  have heq := randomizerHashInput_injective h
  apply Prod.ext
  · cases left with
    | mk left trial =>
      cases right with
      | mk right other =>
        cases left
        cases right
        simp_all
  · exact heq.2.2.2.2

theorem derivationCache_randomizer_fresh (seed : MasterSeed) (parameterOutput : Digest)
    (outputs : ChainSecrets) (position : RandomizerPosition) :
    derivationCache seed parameterOutput outputs
      (randomizerInputs (parameterOutput) seed position) = none := by
  rw [derivationCache, cacheRows_apply_of_not_mem _ (chainInputs parameterOutput seed) _
    (randomizerInputs parameterOutput seed position) fun leafIndex chain =>
      randomizerHashInput_ne_keygenHashInput _ _ _ _ _ _ _ (.chain leafIndex chain)]
  exact QueryCache.cacheQuery_of_ne _ _
    (randomizerHashInput_ne_keygenHashInput _ _ _ _ _ _ _ .parameter)

noncomputable def signingDerivationCache (seed : MasterSeed) (parameterOutput : Digest)
    (outputs : ChainSecrets) (randomizers : RandomizerOutputs) : QueryCache HashSpec :=
  cacheTable (derivationCache seed parameterOutput outputs)
    (randomizerInputs (parameterOutput) seed) randomizers

theorem signingDerivationCache_randomizer (seed : MasterSeed) (parameterOutput : Digest)
    (outputs : ChainSecrets) (randomizers : RandomizerOutputs) (position : RandomizerPosition) :
    signingDerivationCache seed parameterOutput outputs randomizers
      (randomizerInputs (parameterOutput) seed position) = some (randomizers position) := by
  have hentry := cacheTable_apply (derivationCache seed parameterOutput outputs)
    (randomizerInputs parameterOutput seed) (randomizerInputs_injective _ _) randomizers position
  rw [signingDerivationCache]
  -- Abstract the table so the kernel never evaluates it when matching the two cache types.
  generalize cacheTable (derivationCache seed parameterOutput outputs)
    (randomizerInputs parameterOutput seed) randomizers = table at hentry ⊢
  exact hentry

noncomputable def prepareRandomizers (parameter : PublicParameter) (seed : MasterSeed) :
    OracleComp HashSpec RandomizerOutputs := queryTable (randomizerInputs parameter seed)

theorem evalDistEq_prepareRandomizers (seed : MasterSeed) (parameterOutput : Digest)
    (outputs : ChainSecrets) :
    (simulateQ randomOracle (prepareRandomizers (parameterOutput) seed)).run
      (derivationCache seed parameterOutput outputs) =ᵈ
        (fun randomizers => (randomizers, signingDerivationCache seed parameterOutput outputs randomizers)) <$>
          sampleRandomizerOutputs :=
  evalDistEq_queryTable_fresh _ (randomizerInputs_injective _ seed) _
    (derivationCache_randomizer_fresh seed parameterOutput outputs)

theorem evalDist_prepareRandomizers [MeasurableSpace (RandomizerOutputs × QueryCache HashSpec)]
    (seed : MasterSeed) (parameterOutput : Digest) (outputs : ChainSecrets) :
    𝒟[(simulateQ randomOracle (prepareRandomizers (parameterOutput) seed)).run
      (derivationCache seed parameterOutput outputs)] =
        𝒟[(fun randomizers => (randomizers, signingDerivationCache seed parameterOutput outputs randomizers)) <$>
          sampleRandomizerOutputs] :=
  (evalDistEq_prepareRandomizers seed parameterOutput outputs).evalDist_eq

end Xmss.Generic.Seeded
