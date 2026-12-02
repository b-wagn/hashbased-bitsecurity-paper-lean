import Xmss.Proof.Generic.RandomizedStatement

open OracleComp OracleSpec

namespace Xmss.Generic.DeterministicSigning

variable [Code]

set_option backward.isDefEq.respectTransparency false

variable {D R : Type} [DecidableEq D]

/-- All queries along this execution have the stated answers in the cache. -/
inductive Resolves (cache : QueryCache (D →ₒ R)) {α : Type} : OracleComp (D →ₒ R) α → α → Prop
  | pure (value : α) : Resolves cache (pure value) value
  | query (input : D) (answer : R) (hanswer : cache input = some answer)
      (next : R → OracleComp (D →ₒ R) α) (value : α)
      (tail : Resolves cache (next answer) value) :
      Resolves cache (liftM ((D →ₒ R).query input) >>= next) value

omit [DecidableEq D] in
omit [Code] in
theorem Resolves.mono {α : Type} {left right : QueryCache (D →ₒ R)}
    {computation : OracleComp (D →ₒ R) α} {value : α}
    (h : Resolves left computation value) (hle : left ≤ right) : Resolves right computation value := by
  induction h with
  | pure value => exact .pure value
  | query input answer hanswer next value _ ih => exact .query input answer (hle hanswer) next value ih

variable [SampleableType R]

omit [Code] in
theorem cache_le_of_run {α : Type} (computation : OracleComp (D →ₒ R) α)
    (before : QueryCache (D →ₒ R)) (result : α × QueryCache (D →ₒ R))
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) : before ≤ result.2 := by
  induction computation using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at h
      subst result
      exact le_rfl
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨step, hstep, htail⟩ := h
      exact (QueryImpl.withCaching_cache_le _ input before step hstep).trans (ih step.1 step.2 result htail)

omit [Code] in
theorem query_caches (input : D) (before : QueryCache (D →ₒ R))
    (result : R × QueryCache (D →ₒ R))
    (h : result ∈ support ((randomOracle (spec := D →ₒ R) input).run before)) :
    result.2 input = some result.1 := by
  cases hc : before input with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, support_map] at h
      obtain ⟨answer, _, rfl⟩ := h
      exact QueryCache.cacheQuery_self _ _ _
  | some answer =>
      rw [QueryImpl.withCaching_run_some _ hc, mem_support_pure_iff] at h
      subst result
      exact hc

omit [Code] in
theorem resolves_of_run {α : Type} (computation : OracleComp (D →ₒ R) α)
    (before : QueryCache (D →ₒ R)) (result : α × QueryCache (D →ₒ R))
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) :
    Resolves result.2 computation result.1 := by
  induction computation using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at h
      subst result
      exact .pure value
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨step, hstep, htail⟩ := h
      have hle := cache_le_of_run (next step.1) step.2 result htail
      exact .query input step.1 (hle (query_caches input before step hstep)) next result.1
        (ih step.1 step.2 result htail)

omit [Code] in
/-- `resolves_of_run` with the result's value and cache as separate arguments. Use it when they are
concrete terms: the plain form leaves `(value, after).2` to be matched against `after`, and a type
checker that unfolds a large cache definition before reducing that projection may not finish. -/
theorem resolves_of_run' {α : Type} (computation : OracleComp (D →ₒ R) α)
    (before : QueryCache (D →ₒ R)) (value : α) (after : QueryCache (D →ₒ R))
    (h : (value, after) ∈ support ((simulateQ randomOracle computation).run before)) :
    Resolves after computation value :=
  resolves_of_run computation before (value, after) h

omit [Code] in
/-- `cache_le_of_run` with the result's value and cache as separate arguments; see
`resolves_of_run'`. -/
theorem cache_le_of_run' {α : Type} (computation : OracleComp (D →ₒ R) α)
    (before : QueryCache (D →ₒ R)) (value : α) (after : QueryCache (D →ₒ R))
    (h : (value, after) ∈ support ((simulateQ randomOracle computation).run before)) :
    before ≤ after :=
  cache_le_of_run computation before (value, after) h

omit [Code] in
theorem Resolves.run_eq_pure {α : Type} {cache : QueryCache (D →ₒ R)}
    {computation : OracleComp (D →ₒ R) α} {value : α}
    (h : Resolves cache computation value) :
    (simulateQ randomOracle computation).run cache = Pure.pure (value, cache) := by
  induction h with
  | pure value => rfl
  | query input answer hanswer next value _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        QueryImpl.withCaching_run_some _ hanswer, pure_bind, ih]

end Xmss.Generic.DeterministicSigning
