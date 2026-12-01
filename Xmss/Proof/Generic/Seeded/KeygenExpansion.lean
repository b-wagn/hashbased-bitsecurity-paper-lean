import Xmss.Proof.Generic.Seeded.FreshTable
import Xmss.Proof.Generic.Seeded.SeedGuessing
import Xmss.Proof.Generic.IdealStatement
import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
import VCVio.OracleComp.QueryTracking.Unpredictability

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

set_option backward.isDefEq.respectTransparency false

abbrev ChainSecrets := LeafIndex → ChainIndex → Digest

def chainInputs (parameter : PublicParameter) (seed : MasterSeed) (leafIndex : LeafIndex) (chain : ChainIndex) :
    HashInput := keygenHashInput parameter (.chain leafIndex chain) seed

theorem chainInputs_injective (parameter : PublicParameter) (seed : MasterSeed)
    (leafIndex leafIndex' : LeafIndex) (chain chain' : ChainIndex)
    (h : chainInputs parameter seed leafIndex chain = chainInputs parameter seed leafIndex' chain') :
    leafIndex = leafIndex' ∧ chain = chain' :=
  KeygenDomain.chain.inj (keygenHashInput_domain_seed_eq h).1

def parameterCache (seed : MasterSeed) (output : Digest) : QueryCache HashSpec :=
  (∅ : QueryCache HashSpec).cacheQuery (keygenHashInput 0 .parameter seed) output

theorem parameterCache_chain_fresh (seed : MasterSeed) (output : Digest)
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex) :
    parameterCache seed output (chainInputs parameter seed leafIndex chain) = none := by
  apply QueryCache.cacheQuery_of_ne
  intro h
  have hdomain := (keygenHashInput_domain_seed_eq h).1
  cases hdomain

def derivationCache (seed : MasterSeed) (parameterOutput : Digest) (outputs : ChainSecrets) :
    QueryCache HashSpec :=
  cacheRows (parameterCache seed parameterOutput) (chainInputs (parameterOutput) seed) outputs

def deriveChainSecrets (parameter : PublicParameter) (seed : MasterSeed) :
    OracleComp HashSpec (LeafIndex → ChainIndex → Digest) :=
  sequenceFin fun leafIndex => sequenceFin fun chain =>
    deriveKey parameter (.chain leafIndex chain) seed

noncomputable def drawChainSecrets : ProbComp ChainSecrets :=
  sequenceFin fun _ : LeafIndex => sequenceFin fun _ : ChainIndex => $ᵗ Digest

theorem deriveChainSecrets_eq_map (parameter : PublicParameter) (seed : MasterSeed) :
    deriveChainSecrets parameter seed =
      sequenceFin (fun leafIndex => sequenceFin fun chain =>
        (liftM (HashSpec.query (chainInputs parameter seed leafIndex chain)) : OracleComp HashSpec Digest)) := by
  simp only [deriveChainSecrets, deriveKey, Hashing.oracleHash, chainInputs]
  rfl

/-- The actual WOTS derivation loop, including its final cache, equals fresh full-output sampling. -/
theorem run_deriveChainSecrets (seed : MasterSeed) (parameterOutput : Digest) :
    (simulateQ randomOracle (deriveChainSecrets (parameterOutput) seed)).run
      (parameterCache seed parameterOutput) =
        (fun outputs => (outputs, derivationCache seed parameterOutput outputs)) <$>
          drawChainSecrets := by
  rw [deriveChainSecrets_eq_map,
    run_sequenceFin_rows_fresh _
      (fun leafIndex chain leafIndex' chain' => chainInputs_injective _ seed leafIndex leafIndex' chain chain')
      _ (parameterCache_chain_fresh seed parameterOutput _)]
  simp only [bind_pure_comp, drawChainSecrets, derivationCache]
  try rfl

theorem evalDistEq_drawChainSecrets : drawChainSecrets =ᵈ ($ᵗ ChainSecrets) :=
  (evalDistEq_sequenceFin_congr _ _ fun _ => evalDistEq_sequenceFin_uniform _).trans
    (evalDistEq_sequenceFin_uniform _)

theorem evalDistEq_deriveChainSecrets (seed : MasterSeed) (parameterOutput : Digest) :
    (simulateQ randomOracle (deriveChainSecrets (parameterOutput) seed)).run
      (parameterCache seed parameterOutput) =ᵈ
        (fun outputs => (outputs, derivationCache seed parameterOutput outputs)) <$>
          ($ᵗ ChainSecrets) := by
  rw [run_deriveChainSecrets]
  exact evalDistEq_drawChainSecrets.map _

def deriveParametersAndSecrets (seed : MasterSeed) :
    OracleComp HashSpec (PublicParameter × (LeafIndex → ChainIndex → Digest)) := do
  let parameter ← deriveKey 0 .parameter seed
  let secrets ← deriveChainSecrets parameter seed
  return (parameter, secrets)

theorem run_deriveParameter (seed : MasterSeed) :
    (simulateQ randomOracle (deriveKey 0 .parameter seed : OracleComp HashSpec Digest)).run ∅ =
      (fun output => (output, parameterCache seed output)) <$> ($ᵗ Digest) := by
  have hquery : (deriveKey 0 .parameter seed : OracleComp HashSpec Digest) =
      (liftM (HashSpec.query (keygenHashInput 0 .parameter seed)) :
        OracleComp HashSpec Digest) := rfl
  rw [hquery, simulateQ_spec_query, QueryImpl.withCaching_run_none _ (QueryCache.empty_apply _)]
  rfl

/-- Exact joint distribution of the derived values and every full answer retained by the oracle. -/
theorem evalDistEq_deriveParametersAndSecrets (seed : MasterSeed) :
    (simulateQ randomOracle (deriveParametersAndSecrets seed)).run ∅ =ᵈ
      (do
        let parameterOutput ← $ᵗ Digest
        let outputs ← $ᵗ ChainSecrets
        pure ((parameterOutput, outputs),
          derivationCache seed parameterOutput outputs) : ProbComp _) := by
  simp only [deriveParametersAndSecrets, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]
  rw [run_deriveParameter]
  simp only [bind_map_left, bind_pure_comp]
  refine EvalDistEq.bind_right _ fun parameterOutput => ?_
  change (fun result => ((parameterOutput, result.1), result.2)) <$>
    (simulateQ randomOracle (deriveChainSecrets (parameterOutput) seed)).run
      (parameterCache seed parameterOutput) =ᵈ _
  refine ((evalDistEq_deriveChainSecrets seed parameterOutput).map _).trans ?_
  simp only [Functor.map_map]
  exact EvalDistEq.refl _

theorem evalDist_deriveParametersAndSecrets (seed : MasterSeed)
    [MeasurableSpace ((PublicParameter × ChainSecrets) × QueryCache HashSpec)] :
    𝒟[(simulateQ randomOracle (deriveParametersAndSecrets seed)).run ∅] =
      𝒟[do
        let parameterOutput ← $ᵗ Digest
        let outputs ← $ᵗ ChainSecrets
        pure ((parameterOutput, outputs),
          derivationCache seed parameterOutput outputs)] :=
  (evalDistEq_deriveParametersAndSecrets seed).evalDist_eq

end Xmss.Generic.Seeded
