import Xmss.Proof.Generic.IdealStatement
import Xmss.Proof.Generic.StatementLemmas
import VCVio.OracleComp.Constructions.SampleableType.Measure

open OracleComp OracleSpec

namespace Xmss.Generic

variable [Code]

def SecretKey.withoutPrecomputation
    (parameter : PublicParameter) (chainStart : LeafIndex → ChainIndex → Digest) :
    SecretKey :=
  ⟨parameter, chainStart,
    Vector.replicate lifetime (Vector.replicate Code.numChains (Vector.replicate chainLength 0)),
    Vector.replicate (treeHeight + 1) (Vector.replicate lifetime 0)⟩

open Xmss.Generic.Hashing Xmss.Generic.Wots Xmss.Generic.Merkle Xmss.Generic.Verify Xmss.Generic.Keygen Xmss.Generic.Signing

noncomputable def Keygen.keygen : OracleComp OracleWorld (PublicKey × SecretKey) := do
  let parameter ← liftM samplePublicParameter
  let secret ← liftM sampleSecret
  let root ← liftM
    (treeNode parameter secret treeHeight rootNode : OracleComp HashSpec Digest)
  return (⟨root, parameter⟩, SecretKey.withoutPrecomputation parameter secret)

attribute [irreducible] keygen

def Signing.signedChainValues {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (encoding : Encoding) :
    m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    chainWalk secretKey.parameter leafIndex chain 0 (encoding chain).val
      (secretKey.chainStart leafIndex chain)

def Signing.authenticationPath {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) : m (Fin treeHeight → Digest) :=
  sequenceFin fun level =>
    treeNode secretKey.parameter secretKey.chainStart level.val
      (authenticationPathNode leafIndex level)

def Signing.signWithEncoding {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (encoding : Encoding) : m Signature := do
  let chainValue ← signedChainValues secretKey leafIndex encoding
  let authPath ← authenticationPath secretKey leafIndex
  return ⟨randomness, chainValue, authPath⟩

noncomputable def Signing.signAttempt {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) : m (Option Signature) := do
  let digest ← encodingHash secretKey.parameter leafIndex message randomness
  match Code.decodeDigest digest with
  | none => pure none
  | some encoding => some <$> signWithEncoding secretKey leafIndex randomness encoding

noncomputable def Signing.sign (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) : OracleComp OracleWorld (Option Signature) := do
  let randomness ← liftM signingRandomness
  liftM (signAttempt secretKey leafIndex message randomness :
    OracleComp HashSpec (Option Signature))

theorem Signing.sign_eq (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) :
    sign secretKey leafIndex message = (do
      let randomness ← liftM signingRandomness
      liftM (signAttempt secretKey leafIndex message randomness :
        OracleComp HashSpec (Option Signature))) := rfl

attribute [irreducible] sign

noncomputable def Signing.signBoundedAttempts : Nat → SecretKey → LeafIndex → Message →
    OracleComp OracleWorld (Option Signature)
  | 0, _secretKey, _leafIndex, _message => pure none
  | attempts + 1, secretKey, leafIndex, message => do
      let randomness ← liftM signingRandomness
      let result ← liftM (signAttempt secretKey leafIndex message randomness :
        OracleComp HashSpec (Option Signature))
      match result with
      | some signature => pure (some signature)
      | none => signBoundedAttempts attempts secretKey leafIndex message

noncomputable def Signing.cappedSign (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) : OracleComp OracleWorld (Option Signature) :=
  signBoundedAttempts Code.signingAttemptLimit secretKey leafIndex message

theorem Signing.cappedSign_eq (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) :
    cappedSign secretKey leafIndex message =
      signBoundedAttempts Code.signingAttemptLimit secretKey leafIndex message := rfl

attribute [irreducible] cappedSign

def Keygen.erasePrecomputation (secretKey : SecretKey) : SecretKey :=
  SecretKey.withoutPrecomputation secretKey.parameter secretKey.chainStart

/-- Rewrite with this rather than leaving `(erasePrecomputation key).parameter = key.parameter` to
definitional unfolding: for a concrete key, a type checker may compare the two keys field by field,
including their `lifetime`-long vectors, which external checkers such as nanoda cannot finish. The
proof goes through `cases` so that `simp` records the rewrite instead of applying it definitionally. -/
theorem Keygen.erasePrecomputation_parameter (secretKey : SecretKey) :
    (erasePrecomputation secretKey).parameter = secretKey.parameter := by
  cases secretKey; rfl

/-- See `Keygen.erasePrecomputation_parameter`. -/
theorem Keygen.erasePrecomputation_chainStart (secretKey : SecretKey) :
    (erasePrecomputation secretKey).chainStart = secretKey.chainStart := by
  cases secretKey; rfl

def Keygen.erasePrecomputedKeyResult (result : PublicKey × SecretKey) :
    PublicKey × SecretKey :=
  (result.1, erasePrecomputation result.2)

theorem Keygen.erasePrecomputedKeygen_eq_keygen :
    erasePrecomputedKeyResult <$> precomputedKeygen = keygen := by
  unfold precomputedKeygen keygen
  simp only [erasePrecomputedKeyResult, erasePrecomputation,
    precomputedSecretKey, map_bind, map_pure]
  apply bind_congr
  intro parameter
  apply bind_congr
  intro secret
  rw [bind_pure_comp, bind_pure_comp]
  rw [← liftM_map, ← liftM_map]
  apply congrArg (fun computation : OracleComp HashSpec (PublicKey × SecretKey) =>
    (liftM computation : OracleComp OracleWorld (PublicKey × SecretKey)))
  calc
    (fun result : Digest × QueryLog HashSpec =>
        (PublicKey.mk result.1 parameter,
          SecretKey.withoutPrecomputation parameter secret)) <$>
        (treeNode parameter secret treeHeight rootNode :
          OracleComp HashSpec Digest).withQueryLog =
      (fun root : Digest =>
        (PublicKey.mk root parameter,
          SecretKey.withoutPrecomputation parameter secret)) <$>
        (Prod.fst <$> (treeNode parameter secret treeHeight rootNode :
          OracleComp HashSpec Digest).withQueryLog) := by
            rw [Functor.map_map]
    _ = _ := congrArg
      (fun computation : OracleComp HashSpec Digest =>
        (fun root : Digest =>
          (PublicKey.mk root parameter,
            SecretKey.withoutPrecomputation parameter secret)) <$> computation)
      (loggingOracle.fst_map_run_simulateQ
        (treeNode parameter secret treeHeight rootNode :
          OracleComp HashSpec Digest))

end Xmss.Generic
