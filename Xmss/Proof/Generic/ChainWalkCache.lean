import Xmss.Proof.Generic.ChainOraclePresampling

open OracleComp OracleSpec

namespace Xmss.Generic

variable [Code]

theorem simulate_chainWalk_run_eq_pure_of_table_matches
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (chain : ChainIndex) (table : ChainValueIndex → Digest)
    (hseeds : ChainTableSeedsMatch secretKey chain table)
    (hedges : ChainTableEdgesMatch cache secretKey.parameter chain table)
    (leafIndex : LeafIndex) : ∀ (steps : Nat) (hsteps : steps < chainLength),
    (simulateQ randomOracle
      (Wots.chainWalk secretKey.parameter leafIndex chain 0 steps
        (secretKey.chainStart leafIndex chain))).run cache =
      pure (table (leafIndex, ⟨steps, hsteps⟩), cache) := by
  intro steps
  induction steps with
  | zero =>
      intro hsteps
      simp [Wots.chainWalk, hseeds leafIndex]
  | succ steps ih =>
      intro hsteps
      have hprevious : steps < chainLength := by omega
      have hedgeStep : steps < chainLength - 1 := by omega
      rw [Wots.chainWalk, simulateQ_bind, StateT.run_bind,
        ih hprevious]
      simp only [pure_bind]
      split
      · rename_i hvalid
        simp only [zero_add] at hvalid ⊢
        let edge : ChainEdgeIndex := (leafIndex, ⟨steps, hedgeStep⟩)
        obtain ⟨output, hcached, htarget⟩ := hedges edge
        let input := chainTableEdgeInput
          secretKey.parameter chain table edge
        simp only [Hashing.chainHash, Hashing.tweakableHash, Hashing.oracleHash,
          HasQuery.query, simulateQ_spec_query]
        change (randomOracle input).run cache = _
        rw [randomOracle, QueryImpl.withCaching_run_some _ hcached]
        simp [htarget, chainTableEdgeTarget, chainStepNextDigit, edge]
      · rename_i hinvalid
        omega


end Xmss.Generic
