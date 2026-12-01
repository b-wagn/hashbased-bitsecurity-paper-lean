import Xmss.Proof.Generic.CappedSigningLogReplay

open OracleComp OracleSpec ENNReal

namespace Xmss.Generic

variable [Code]

/-- The five cryptographic failure mechanisms, without coordinate indices. -/
inductive GlobalBadEvent where
  | encoding
  | chain
  | suffixCollision
  | leaf
  | merkle
deriving DecidableEq

instance : Fintype GlobalBadEvent where
  elems := {.encoding, .chain, .suffixCollision, .leaf, .merkle}
  complete x := by cases x <;> simp

end Xmss.Generic
