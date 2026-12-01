import Xmss.Proof.Generic.Deterministic.Replay
import Xmss.Proof.Generic.Deterministic.Memoize
import Xmss.Proof.Generic.Seeded.Erasure

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

open DeterministicSigning

variable {Request Answer : Type} [DecidableEq Request]

omit [Code] in
theorem erases_pure_of_resolves {α : Type} {known : QueryCache HashSpec}
    {computation : OracleComp HashSpec α} {value : α} (h : Resolves known computation value) :
    Erases known computation (pure value) := by
  induction h with
  | pure value => exact .pure value
  | query input answer hanswer next value _ ih => exact Erases.skip (known := known) input answer hanswer next _ ih

omit [Code] in
theorem keeps_bind_of_resolves {α β : Type} {known : QueryCache HashSpec}
    {computation : OracleComp HashSpec α} {value : α} (h : Resolves known computation value)
    (left right : α → OracleComp OracleWorld β)
    (htail : Erases (worldKnown known) (left value) (right value)) :
    Erases (worldKnown known) ((liftM computation : OracleComp OracleWorld α) >>= left)
      (liftM computation >>= right) := by
  induction h with
  | pure value => simpa only [liftM_pure, pure_bind] using htail
  | query input answer hanswer next value _ ih =>
      simp only [liftM_bind, bind_assoc]
      change Erases _ (liftM (OracleWorld.query (.inr input)) >>= _)
        (liftM (OracleWorld.query (.inr input)) >>= _)
      exact Erases.cached (known := worldKnown known) (Sum.inr input) answer hanswer _ _ (ih htail)

def runSigning {α : Type} (sign : Request → OracleComp HashSpec Answer)
    (computation : OracleComp (OracleWorld + (Request →ₒ Answer)) α) : OracleComp OracleWorld α :=
  simulateQ ((QueryImpl.ofLift OracleWorld (OracleComp OracleWorld)) +
    (⟨fun request => (liftM (sign request) : OracleComp OracleWorld Answer)⟩ :
      QueryImpl (Request →ₒ Answer) (OracleComp OracleWorld))) computation

omit [Code] [DecidableEq Request] in
theorem runSigning_pure {α : Type} (sign : Request → OracleComp HashSpec Answer) (value : α) :
    runSigning sign (pure value : OracleComp (OracleWorld + (Request →ₒ Answer)) α) =
      pure value := by
  simp [runSigning]

omit [Code] [DecidableEq Request] in
theorem runSigning_query_inl {α : Type} (sign : Request → OracleComp HashSpec Answer)
    (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp (OracleWorld + (Request →ₒ Answer)) α) :
    runSigning sign
        (liftM (OracleSpec.query (spec := OracleWorld + (Request →ₒ Answer)) (.inl input)) >>=
          next) =
      liftM (OracleWorld.query input) >>= fun answer => runSigning sign (next answer) := by
  simp [runSigning]

omit [Code] [DecidableEq Request] in
theorem runSigning_query_inr {α : Type} (sign : Request → OracleComp HashSpec Answer)
    (input : Request) (next : Answer → OracleComp (OracleWorld + (Request →ₒ Answer)) α) :
    runSigning sign
        (liftM (OracleSpec.query (spec := OracleWorld + (Request →ₒ Answer)) (.inr input)) >>=
          next) =
      (liftM (sign input) : OracleComp OracleWorld Answer) >>=
        fun answer => runSigning sign (next answer) := by
  simp [runSigning]

omit [Code] in
theorem erases_memoize {α : Type} (known : QueryCache HashSpec)
    (sign : Request → OracleComp HashSpec Answer) (replies : Request → Answer)
    (hknown : ∀ request, Resolves known (sign request) (replies request))
    (computation : OracleComp (OracleWorld + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer))
    (hcache : ∀ request answer, cache request = some answer → answer = replies request) :
    Erases (worldKnown known) (runSigning sign computation)
      (runSigning sign (memoize computation cache)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      rw [memoize_pure, runSigning_pure]
      exact .pure value
  | query_bind input next ih =>
      cases input with
      | inl input =>
          rw [memoize_base, runSigning_query_inl, runSigning_query_inl]
          exact .query input _ _ (fun answer => ih answer cache hcache)
      | inr input =>
          rw [memoize_request]
          cases hc : cache input with
          | some answer =>
              have ha := hcache input answer hc
              subst answer
              rw [runSigning_query_inr]
              exact (erases_pure_of_resolves (hknown input)).lift_hash.bind_known _ _
                (ih (replies input) cache hcache)
          | none =>
              rw [runSigning_query_inr, runSigning_query_inr]
              apply keeps_bind_of_resolves (hknown input)
              apply ih
              intro request answer hanswer
              by_cases heq : request = input
              · subst request
                rw [QueryCache.cacheQuery_self] at hanswer
                exact (Option.some.inj hanswer).symm
              · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hanswer
                exact hcache request answer hanswer

end Xmss.Generic.Seeded
