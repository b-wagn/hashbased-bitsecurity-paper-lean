import «SLH-DSA-SHAKE-128s».Proof.SensitiveQuery

/-!
# Bind congruence for equal laws

This file holds the one congruence lemma that `RedrawCell` uses to compare presentations of the
same run: binding a common continuation after two computations of the same law gives the same
law.
-/

open OracleComp OracleSpec ENNReal

namespace SlhDsaSecurity.LazyBridge

variable {ι : Type} {spec : OracleSpec ι} {σ : Type}

/-- **Bind congruence.** Binding a common continuation after two computations of the same law
gives the same law. -/
theorem evalDist_bind_congr_right {α β : Type} {oa ob : ProbComp α} (hlaw : oa =ᵈ ob)
    (k : α → ProbComp β) : oa >>= k =ᵈ ob >>= k :=
  hlaw.bind_left k

end SlhDsaSecurity.LazyBridge
