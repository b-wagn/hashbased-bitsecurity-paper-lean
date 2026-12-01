import Xmss.Proof.Generic.ForgeryBadEvents
import Xmss.Proof.Generic.StatementLemmas

open OracleSpec

namespace Xmss.Generic

open Xmss.Generic.Hashing Xmss.Generic.Wots Xmss.Generic.Merkle Xmss.Generic.Verify Xmss.Generic.Keygen Xmss.Generic.Signing

variable [Code]

noncomputable def Verify.verifyFromCache (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) : Bool :=
  match CacheView.decodedEncoding cache publicKey.parameter leafIndex
        (message, signature.randomness) with
  | none => false
  | some encoding =>
      decide (Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
        (signaturePath signature) 0 treeHeight
        (CacheView.leafHash cache publicKey.parameter leafIndex
          (Xmss.Generic.recoveredEndpoints
            (fun chain => CacheView.chainStep cache publicKey.parameter leafIndex chain)
            encoding signature.chainValue)) = publicKey.root)

theorem Verify.verifyFromCache_eq_true_iff (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    verifyFromCache cache publicKey leafIndex message signature = true ↔
      ∃ encoding,
        CacheView.decodedEncoding cache publicKey.parameter leafIndex
            (message, signature.randomness) = some encoding ∧
        Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
          (signaturePath signature) 0 treeHeight
          (CacheView.leafHash cache publicKey.parameter leafIndex
            (Xmss.Generic.recoveredEndpoints
              (fun chain => CacheView.chainStep cache publicKey.parameter leafIndex chain)
              encoding signature.chainValue)) = publicKey.root := by
  unfold verifyFromCache
  split <;> rename_i hdecode
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨encoding, hencoding, _⟩
    rw [hdecode] at hencoding
    cases hencoding
  · simp only [decide_eq_true_eq]
    constructor
    · intro hroot
      exact ⟨_, hdecode, hroot⟩
    · rintro ⟨encoding, hencoding, hroot⟩
      rw [hdecode] at hencoding
      cases hencoding
      exact hroot

/-- Two distinct accepted openings at one leaf index yield a concrete cache-level bad event. -/
theorem Verify.sameLeafIndex_badEvent_of_verifyFromCache
    (cache : QueryCache HashSpec) (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signedMessage forgedMessage : Message)
    (signedSignature forgedSignature : Signature)
    (hsigned : verifyFromCache cache publicKey leafIndex signedMessage signedSignature = true)
    (hforged : verifyFromCache cache publicKey leafIndex forgedMessage forgedSignature = true)
    (hstrong : signedMessage ≠ forgedMessage ∨ signedSignature ≠ forgedSignature) :
    ∃ signedEncoding forgedEncoding,
      ∃ hsignedEncoding : CacheView.decodedEncoding cache publicKey.parameter leafIndex
          (signedMessage, signedSignature.randomness) = some signedEncoding,
      ∃ _hforgedEncoding : CacheView.decodedEncoding cache publicKey.parameter leafIndex
          (forgedMessage, forgedSignature.randomness) = some forgedEncoding,
      ∃ event, SameLeafIndexBadEventOccurs cache publicKey.parameter leafIndex
        signedMessage forgedMessage signedEncoding forgedEncoding
        signedSignature forgedSignature
        (CacheView.decodedEncoding_valid hsignedEncoding) event := by
  obtain ⟨signedEncoding, hsignedEncoding, hsignedRoot⟩ :=
    (verifyFromCache_eq_true_iff cache publicKey leafIndex signedMessage signedSignature).mp hsigned
  obtain ⟨forgedEncoding, hforgedEncoding, hforgedRoot⟩ :=
    (verifyFromCache_eq_true_iff cache publicKey leafIndex forgedMessage forgedSignature).mp hforged
  have hroot := hforgedRoot.trans hsignedRoot.symm
  obtain ⟨event, hevent⟩ := Verify.sameLeafIndex_forgery_has_badEvent
    cache publicKey.parameter leafIndex signedMessage forgedMessage
    signedEncoding forgedEncoding signedSignature forgedSignature
    hsignedEncoding hforgedEncoding hroot hstrong
  exact ⟨signedEncoding, forgedEncoding, hsignedEncoding, hforgedEncoding, event, hevent⟩

end Xmss.Generic
