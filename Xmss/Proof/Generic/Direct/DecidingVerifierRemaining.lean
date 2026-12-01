import Xmss.Proof.Generic.Direct.DecidingVerifierCount
import Xmss.Proof.Generic.Direct.ForgedEncodingQuery

/-! The path count retains the digit fixed by the cached encoding hash. -/

open OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false

namespace Xmss.Generic.Deciding

variable [Code]

open Direct

theorem expectedSimulatedQueryCount_verify_remaining_le (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (publicKey : PublicKey)
    (hparam : publicKey.parameter = secretKey.parameter) (leafIndex : LeafIndex)
    (message : Message) (signature : Signature) (chain : ChainIndex)
    (initialCache : QueryCache HashSpec) (encoding : Encoding)
    (hdecode : CacheView.decodedEncoding initialCache publicKey.parameter leafIndex
      (message, signature.randomness) = some encoding) :
    expectedSimulatedQueryCount romImpl
      (RandomOracle.IsRelevantHashQuery fun input =>
        decidingTargetInput secretKey cache leafIndex chain input ≠ input)
      (precomputedScheme.verify publicKey leafIndex message signature) initialCache ≤
      (decidingQueryBound - (encoding chain).val : ℕ) := by
  classical
  let input := CacheView.encodingInput publicKey.parameter leafIndex
    (message, signature.randomness)
  let p := RandomOracle.IsRelevantHashQuery fun input =>
    decidingTargetInput secretKey cache leafIndex chain input ≠ input
  obtain ⟨output, hcached⟩ := CacheView.encodingInput_cached_of_decode_some
    initialCache publicKey.parameter leafIndex message signature.randomness encoding hdecode
  have hdigest : Code.decodeDigest output = some encoding := by
    simpa [CacheView.decodedEncoding, CacheView.encodingHash,
      CacheView.digestAt, hcached] using hdecode
  have hquery : (romImpl (.inr input)).run initialCache = pure (output, initialCache) := by
    change (randomOracle input).run initialCache = _
    exact QueryImpl.withCaching_run_some _ hcached
  have hnot : ¬ p (.inr input) := by
    intro h
    have hd := isDecidingInput_of_decidingTargetInput_ne secretKey cache leafIndex chain input h
    rw [← hparam] at hd
    exact not_isDecidingInput_encoding publicKey.parameter leafIndex chain leafIndex _ hd
  change expectedSimulatedQueryCount romImpl p
    (liftComp (Verify.verify publicKey leafIndex message signature :
      OracleComp HashSpec Bool) OracleWorld) initialCache ≤ _
  rw [concrete_verify_eq_query_bind, liftComp_bind]
  change expectedSimulatedQueryCount romImpl p
    (liftM (OracleWorld.query (.inr input)) >>= fun output =>
      liftComp (verifyAfterDigest publicKey leafIndex signature output) OracleWorld)
        initialCache ≤ _
  rw [expectedSimulatedQueryCount_query_bind, ite_eq_right hnot, zero_add, hquery,
    OracleComp.tsum_prEvent_pure_mul]
  unfold verifyAfterDigest
  rw [hdigest]
  apply expectedSimulatedQueryCount_le_of_isQueryBoundP
  apply OracleComp.IsQueryBoundP.liftComp_subSpec
    (p := fun input => decidingTargetInput secretKey cache leafIndex chain input ≠ input)
    (fun _ => Iff.rfl)
  exact verify_after_decode_isQueryBoundP_deciding_remaining secretKey.parameter leafIndex chain
    _ (fun input h => isDecidingInput_of_decidingTargetInput_ne secretKey cache leafIndex chain
      input h) publicKey hparam encoding signature

end Xmss.Generic.Deciding
