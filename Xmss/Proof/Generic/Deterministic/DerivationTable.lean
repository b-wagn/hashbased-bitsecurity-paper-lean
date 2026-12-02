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

omit [Code] in
/-- A hash cache read through `HashInput →ₒ BitVec digestBits`, the spec generic lemmas instantiate,
equals the cache read through `HashSpec`. Rewrite with this, rather than leaving the two readings to
definitional unfolding: for a concrete cache, some external type checkers (con-leche, con-ron) then
evaluate the cache itself. -/
theorem hashCache_apply (cache : QueryCache HashSpec) (input : HashInput) :
    @QueryCache.toFn HashInput (HashInput →ₒ BitVec digestBits) cache input = cache input := rfl

omit [Code] in
/-- `cacheRows_apply_of_not_mem` read through `HashSpec`, the spec `derivationCache` is typed with.
The generic lemma reads the cache through `HashInput →ₒ BitVec digestBits`. Matching the two
readings of a concrete `lifetime`-row table makes some external type checkers (con-leche, con-ron)
evaluate every row. Here the row count is a variable, so they only compare the two specs. -/
theorem cacheRows_hashSpec_apply_of_not_mem {rows cols : Nat} (cache : QueryCache HashSpec)
    (inputs : Fin rows → Fin cols → HashInput) (outputs : Fin rows → Fin cols → BitVec digestBits)
    (input : HashInput) (hinput : ∀ i j, input ≠ inputs i j) :
    @QueryCache.toFn HashInput HashSpec (cacheRows cache inputs outputs) input = cache input :=
  cacheRows_apply_of_not_mem cache inputs outputs input hinput

theorem derivationCache_apply_of_not_mem (seed : MasterSeed) (parameterOutput : Digest)
    (outputs : ChainSecrets) (input : HashInput)
    (hinput : ∀ leafIndex chain, input ≠ chainInputs parameterOutput seed leafIndex chain) :
    derivationCache seed parameterOutput outputs input = parameterCache seed parameterOutput input := by
  rw [derivationCache, cacheRows_hashSpec_apply_of_not_mem _ _ _ input hinput]

theorem derivationCache_randomizer_fresh (seed : MasterSeed) (parameterOutput : Digest)
    (outputs : ChainSecrets) (position : RandomizerPosition) :
    derivationCache seed parameterOutput outputs
      (randomizerInputs (parameterOutput) seed position) = none := by
  rw [derivationCache_apply_of_not_mem _ _ _ (randomizerInputs parameterOutput seed position)
    fun leafIndex chain => randomizerHashInput_ne_keygenHashInput _ _ _ _ _ _ _ (.chain leafIndex chain)]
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
  rw [signingDerivationCache]
  exact (hashCache_apply _ _).symm.trans (cacheTable_apply (derivationCache seed parameterOutput outputs)
    (randomizerInputs parameterOutput seed) (randomizerInputs_injective _ _) randomizers position)

theorem signingDerivationCache_apply_of_not_mem (seed : MasterSeed) (parameterOutput : Digest)
    (outputs : ChainSecrets) (randomizers : RandomizerOutputs) (input : HashInput)
    (hinput : ∀ position, input ≠ randomizerInputs parameterOutput seed position) :
    signingDerivationCache seed parameterOutput outputs randomizers input =
      derivationCache seed parameterOutput outputs input := by
  rw [signingDerivationCache]
  exact (hashCache_apply _ _).symm.trans
    ((cacheTable_apply_of_not_mem _ _ _ input hinput).trans (hashCache_apply _ _))

noncomputable def prepareRandomizers (parameter : PublicParameter) (seed : MasterSeed) :
    OracleComp HashSpec RandomizerOutputs := queryTable (randomizerInputs parameter seed)

theorem evalDistEq_prepareRandomizers (seed : MasterSeed) (parameterOutput : Digest)
    (outputs : ChainSecrets) :
    (simulateQ randomOracle (prepareRandomizers (parameterOutput) seed)).run
      (derivationCache seed parameterOutput outputs) =ᵈ
        (fun randomizers => (randomizers, signingDerivationCache seed parameterOutput outputs randomizers)) <$>
          sampleRandomizerOutputs :=
  evalDistEq_queryTable_fresh _ (randomizerInputs_injective _ seed) _ fun position =>
    (hashCache_apply _ _).trans (derivationCache_randomizer_fresh seed parameterOutput outputs position)

end Xmss.Generic.Seeded
