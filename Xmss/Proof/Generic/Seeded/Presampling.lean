import Xmss.Proof.Generic.Seeded.StoppedRun
import Xmss.Proof.Generic.ConsistentQueryBound

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

omit [Code] in
theorem cacheQuery_comm (cache : QueryCache HashSpec) (left right : HashInput)
    (h : left ≠ right) (a b : Digest) :
    (cache.cacheQuery left a).cacheQuery right b = (cache.cacheQuery right b).cacheQuery left a := by
  ext input
  by_cases hl : input = left
  · subst input
    simp [QueryCache.cacheQuery_of_ne, h]
  · by_cases hr : input = right
    · subst input
      simp [QueryCache.cacheQuery_of_ne, hl]
    · simp [QueryCache.cacheQuery_of_ne, hl, hr]

omit [Code] in
/-- An unobserved query may be sampled early, whether or not the computation later uses it. -/
theorem evalDistEq_presample_fresh {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) (hfresh : cache target = none) :
    (simulateQ romImpl computation).run' cache =ᵈ (do
      let output ← $ᵗ Digest
      (simulateQ romImpl computation).run' (cache.cacheQuery target output)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind input next ih =>
      cases input with
      | inl input =>
          dsimp only [OracleWorld] at next ih ⊢
          have hrun (cache : QueryCache HashSpec) :
              (simulateQ romImpl (liftM (OracleWorld.query (.inl input)) >>= next)).run' cache =
                ((liftM (unifSpec.query input) : ProbComp _) >>= fun answer =>
                  (simulateQ romImpl (next answer)).run' cache) := by
            rw [run'_query_bind]
            change (((fun answer => (answer, cache)) <$> (liftM (unifSpec.query input) : ProbComp _)) >>= _) = _
            exact bind_map_left (m := ProbComp) (fun answer => (answer, cache))
              (liftM (unifSpec.query input) : ProbComp _)
              (fun result => (simulateQ romImpl (next result.1)).run' result.2)
          rw [hrun]
          refine (EvalDistEq.bind_right _ (fun answer => ih answer cache hfresh)).trans ?_
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
          refine EvalDistEq.bind_right _ (fun output => ?_)
          rw [hrun]
          exact EvalDistEq.rfl
      | inr input =>
          dsimp only [OracleWorld] at next ih ⊢
          have hrun (cache : QueryCache HashSpec) :
              (simulateQ romImpl (liftM (OracleWorld.query (.inr input)) >>= next)).run' cache =
                ((randomOracle (spec := HashSpec) input).run cache >>= fun result =>
                  (simulateQ romImpl (next result.1)).run' result.2) := run'_query_bind _ _ _
          by_cases heq : input = target
          · subst target
            rw [hrun, QueryImpl.withCaching_run_none _ hfresh, bind_map_left]
            refine EvalDistEq.bind_right _ (fun output => ?_)
            rw [hrun, QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self _ _ _), pure_bind]
          · have hfresh' (output : Digest) : (cache.cacheQuery input output) target = none := by
              rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm heq), hfresh]
            cases hinput : cache input with
            | some answer =>
                rw [hrun, QueryImpl.withCaching_run_some _ hinput, pure_bind]
                refine (ih answer cache hfresh).trans (EvalDistEq.bind_right _ (fun output => ?_))
                rw [hrun, QueryImpl.withCaching_run_some _ (by
                  rw [QueryCache.cacheQuery_of_ne _ _ heq, hinput]), pure_bind]
            | none =>
                rw [hrun, QueryImpl.withCaching_run_none _ hinput, bind_map_left]
                refine (EvalDistEq.bind_right _
                  (fun answer => ih answer _ (hfresh' answer))).trans ?_
                refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
                refine EvalDistEq.bind_right _ (fun output => ?_)
                rw [hrun, QueryImpl.withCaching_run_none _ (by
                  rw [QueryCache.cacheQuery_of_ne _ _ heq, hinput]), bind_map_left]
                refine EvalDistEq.bind_right _ (fun answer => ?_)
                rw [cacheQuery_comm cache input target heq]

omit [Code] in
theorem evalDistEq_presample_query {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) :
    (simulateQ romImpl computation).run' cache =ᵈ
      ((randomOracle (spec := HashSpec) target).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) := by
  cases hc : cache target with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
      exact evalDistEq_presample_fresh computation cache target hc
  | some output =>
      rw [QueryImpl.withCaching_run_some _ hc, pure_bind]

omit [Code] in
theorem evalDistEq_presample_computation {α β : Type} (computation : OracleComp OracleWorld α)
    (preparation : OracleComp OracleWorld β) (cache : QueryCache HashSpec) :
    (simulateQ romImpl computation).run' cache =ᵈ
      ((simulateQ romImpl preparation).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) := by
  induction preparation using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      refine EvalDistEq.trans (my := (romImpl input).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) ?_
        (EvalDistEq.bind_right _ (fun result => ih result.1 result.2))
      cases input with
      | inl input =>
          simp [romImpl, unifFwdImpl]
          exact (OracleComp.EvalDistEq.bind_const _ _).symm
      | inr input => exact evalDistEq_presample_query computation cache input

omit [Code] in
/-- The output-measure form of `evalDistEq_presample_fresh`. -/
theorem evalDist_presample_fresh {α : Type} [MeasurableSpace α]
    (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) (hfresh : cache target = none) :
    𝒟[(simulateQ romImpl computation).run' cache] = 𝒟[do
      let output ← $ᵗ Digest
      (simulateQ romImpl computation).run' (cache.cacheQuery target output)] :=
  (evalDistEq_presample_fresh computation cache target hfresh).evalDist_eq

omit [Code] in
/-- The output-measure form of `evalDistEq_presample_query`. -/
theorem evalDist_presample_query {α : Type} [MeasurableSpace α]
    (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) :
    𝒟[(simulateQ romImpl computation).run' cache] =
      𝒟[(randomOracle (spec := HashSpec) target).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2] :=
  (evalDistEq_presample_query computation cache target).evalDist_eq

omit [Code] in
/-- The output-measure form of `evalDistEq_presample_computation`. -/
theorem evalDist_presample_computation {α β : Type} [MeasurableSpace α]
    (computation : OracleComp OracleWorld α)
    (preparation : OracleComp OracleWorld β) (cache : QueryCache HashSpec) :
    𝒟[(simulateQ romImpl computation).run' cache] =
      𝒟[(simulateQ romImpl preparation).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2] :=
  (evalDistEq_presample_computation computation preparation cache).evalDist_eq

omit [Code] in
theorem hashQueryBound_after_preparation {α β : Type} (computation : OracleComp OracleWorld α)
    (preparation : OracleComp OracleWorld β) (cache : QueryCache HashSpec) (q : Nat)
    (hbound : HashQueryBound computation cache q) (prepared : β × QueryCache HashSpec)
    (hprepared : prepared ∈ support ((simulateQ romImpl preparation).run cache)) :
    HashQueryBound computation prepared.2 q := by
  intro result hresult
  apply hbound result
  rw [support_eq_of_evalDistEq
    (evalDistEq_presample_computation (countHashQueries computation) preparation cache),
    mem_support_bind_iff]
  exact ⟨prepared, hprepared, hresult⟩

end Xmss.Generic.Seeded
