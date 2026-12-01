import Xmss.Proof.Generic.AdaptiveFreshTarget
import Xmss.Proof.Generic.StatementLemmas
import Xmss.Proof.Common.ExpectedQueryCount

open OracleComp ENNReal

namespace Xmss.Generic.RandomOracle

variable [Code]

open OracleSpec

noncomputable local instance : UniformAnswerMeasure HashSpec :=
  UniformAnswerMeasure.ofFiniteNonempty _

def IsRelevantHashQuery (relevant : HashInput → Prop) : OracleWorld.Domain → Prop
  | .inr input => relevant input
  | .inl _ => False

noncomputable instance (relevant : HashInput → Prop) :
    DecidablePred (IsRelevantHashQuery relevant) :=
  Classical.decPred _

omit [Code] in
/-- Only fresh hits at relevant hash inputs are charged, so unrelated hash domains consume no
collision budget. -/
theorem mixed_adaptive_output_fresh_relevant_hit_from_cache_le_expected
    {α : Type} (computation : OracleComp OracleWorld α)
    (relevant : HashInput → Prop) (target : HashInput → Digest)
    (cache : QueryCache HashSpec) :
    Pr{let result ← (simulateQ romImpl computation).run cache}[∃ input output,
        result.2 input = some output ∧ cache input = none ∧ relevant input ∧
          output = target input] ≤
      expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
        computation cache / ((2 ^ digestBits : Nat) : ENNReal) := by
  classical
  let digestCard : ENNReal := ((2 ^ digestBits : Nat) : ENNReal)
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      refine le_of_eq_of_le (b := 0) ?_ zero_le
      rw [simulateQ_pure]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun result hresult hhit => ?_
      change result ∈ support (pure (value, cache) : ProbComp _) at hresult
      rw [support_pure, Set.mem_singleton_iff] at hresult
      subst result
      obtain ⟨input, output, hcache, hnone, _⟩ := hhit
      simp [hnone] at hcache
  | query_bind query next ih =>
      rcases query with uniformIndex | hashInput
      · change Fin (uniformIndex + 1) → OracleComp OracleWorld α at next
        have hrun :
            (simulateQ romImpl
              (liftM (OracleWorld.query (.inl uniformIndex)) >>= next)).run cache =
            ((unifSpec.query uniformIndex : ProbComp _) >>= fun sampled =>
              (simulateQ romImpl (next sampled)).run cache) := by
          simp [StateT.run_bind, romImpl, unifFwdImpl, QueryImpl.liftTarget_apply]
        have hcount :
            expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                (liftM (OracleWorld.query (.inl uniformIndex)) >>= next) cache =
              ∑' sampled, Pr{let x ← (unifSpec.query uniformIndex : ProbComp _)}[x = sampled] *
                expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                  (next sampled) cache := by
          rw [expectedSimulatedQueryCount_query_bind]
          simp only [IsRelevantHashQuery, ↓reduceIte, zero_add]
          change (∑' result, Pr{let x ← ((fun sampled => (sampled, cache)) <$>
                (unifSpec.query uniformIndex : ProbComp _))}[x = result] *
                expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                  (next result.1) result.2) = _
          rw [OracleComp.tsum_prEvent_map_mul]
        rw [hrun, OracleComp.prEvent_bind_eq_tsum, hcount, div_eq_mul_inv,
          ← ENNReal.tsum_mul_right]
        apply tsum_le_tsum
        intro sampled
        beta_reduce
        rw [mul_assoc]
        gcongr
        exact ih sampled cache
      · change Digest → OracleComp OracleWorld α at next
        by_cases hcached : ∃ output, cache hashInput = some output
        · obtain ⟨output, houtput⟩ := hcached
          have hquery :
              (simulateQ romImpl
                (liftM (OracleWorld.query (.inr hashInput)))).run cache =
              pure ((show OracleWorld.Range (.inr hashInput) from output), cache) := by
            rw [simulateQ_spec_query]
            change (randomOracle (spec := HashSpec) hashInput).run cache = pure (output, cache)
            rw [QueryImpl.withCaching_run_some _ houtput]
          have hrun :
              (simulateQ romImpl
                (liftM (OracleWorld.query (.inr hashInput)) >>= next)).run cache =
              (simulateQ romImpl (next output)).run cache := by
            rw [simulateQ_bind, StateT.run_bind, hquery, pure_bind]
          have hcount :
              expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                  (liftM (OracleWorld.query (.inr hashInput)) >>= next) cache =
                (if relevant hashInput then 1 else 0) +
                  expectedSimulatedQueryCount romImpl
                    (IsRelevantHashQuery relevant) (next output) cache := by
            rw [expectedSimulatedQueryCount_query_bind]
            simp only [IsRelevantHashQuery]
            have hhandler :
                (romImpl (.inr hashInput)).run cache =
                  pure ((show OracleWorld.Range (.inr hashInput) from output), cache) := by
              change (randomOracle (spec := HashSpec) hashInput).run cache = _
              rw [QueryImpl.withCaching_run_some _ houtput]
            rw [hhandler, OracleComp.tsum_prEvent_pure_mul]
            exact congrArg₂ (· + ·) (if_congr Iff.rfl rfl rfl) rfl
          rw [hrun, hcount]
          by_cases hrelevant : relevant hashInput
          · simp only [hrelevant, ite_true]
            exact (ih output cache).trans (by gcongr; exact le_add_left le_rfl)
          · simpa only [hrelevant, ite_false, zero_add] using ih output cache
        · push Not at hcached
          have hnone : cache hashInput = none := Option.eq_none_iff_forall_ne_some.mpr hcached
          have hquery :
              (simulateQ romImpl
                (liftM (OracleWorld.query (.inr hashInput)))).run cache =
              (($ᵗ Digest) >>= fun output =>
                pure (output, cache.cacheQuery hashInput output) : ProbComp _) := by
            rw [simulateQ_spec_query]
            change (randomOracle (spec := HashSpec) hashInput).run cache = _
            rw [QueryImpl.withCaching_run_none _ hnone]
            simp [uniformSampleImpl, map_eq_bind_pure_comp]
          have hrun :
              (simulateQ romImpl
                (liftM (OracleWorld.query (.inr hashInput)) >>= next)).run cache =
              (($ᵗ Digest) >>= fun output =>
                (simulateQ romImpl (next output)).run
                  (cache.cacheQuery hashInput output)) := by
            rw [simulateQ_bind, StateT.run_bind, hquery]
            simp [monad_norm]
          have hcount :
              expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                  (liftM (OracleWorld.query (.inr hashInput)) >>= next) cache =
                (if relevant hashInput then 1 else 0) +
                  ∑' output, Pr{let x ← $ᵗ Digest}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output) := by
            rw [expectedSimulatedQueryCount_query_bind]
            simp only [IsRelevantHashQuery]
            have hhandler : (romImpl (.inr hashInput)).run cache =
                (fun output : Digest =>
                  ((show OracleWorld.Range (.inr hashInput) from output),
                    cache.cacheQuery hashInput output)) <$>
                  ($ᵗ Digest) := by
              change (randomOracle (spec := HashSpec) hashInput).run cache = _
              rw [QueryImpl.withCaching_run_none _ hnone]
              simp [uniformSampleImpl]
            rw [hhandler, OracleComp.tsum_prEvent_map_mul]
            exact congrArg₂ (· + ·) (if_congr Iff.rfl rfl rfl) rfl
          rw [hrun, OracleComp.prEvent_bind_eq_tsum]
          by_cases hrelevant : relevant hashInput
          · have hrest : ∀ output : Digest,
                output ≠ target hashInput →
                Pr{let result ← ((simulateQ romImpl (next output)).run
                    (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ candidateOutput = target input] ≤
                  expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output) / digestCard := by
              intro output hmiss
              calc
                Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ candidateOutput = target input] ≤
                  Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧
                        (cache.cacheQuery hashInput output) input = none ∧
                        relevant input ∧ candidateOutput = target input] := by
                    apply prEvent_mono_of_support
                    intro result hresult
                    rintro ⟨input, candidateOutput, hfinal, hinitial,
                      hinputRelevant, htarget⟩
                    by_cases heq : input = hashInput
                    · subst input
                      have hle := xmssRom_cache_le (next output)
                        (cache.cacheQuery hashInput output) result hresult
                      have hcurrent := hle
                        (QueryCache.cacheQuery_self cache hashInput output)
                      rw [hcurrent] at hfinal
                      cases hfinal
                      exact (hmiss htarget).elim
                    · exact ⟨input, candidateOutput, hfinal, by
                        rw [QueryCache.cacheQuery_of_ne _ _ heq]
                        exact hinitial, hinputRelevant, htarget⟩
                _ ≤ _ := ih output (cache.cacheQuery hashInput output)
            calc
              ∑' output, Pr{let x ← ($ᵗ Digest)}[x = output] *
                  Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ candidateOutput = target input] ≤
                ∑' output, ((if output = target hashInput then
                    Pr{let x ← ($ᵗ Digest)}[x = output] else 0) +
                  Pr{let x ← ($ᵗ Digest)}[x = output] *
                    (expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output) / digestCard)) := by
                  apply tsum_le_tsum
                  intro output
                  beta_reduce
                  by_cases heq : output = target hashInput
                  · rw [ite_eq_left heq]
                    calc
                      Pr{let x ← ($ᵗ Digest)}[x = output] * _ ≤
                          Pr{let x ← ($ᵗ Digest)}[x = output] * 1 :=
                        mul_le_mul' le_rfl (prEvent_le_one _)
                      _ = Pr{let x ← ($ᵗ Digest)}[x = output] := mul_one _
                      _ ≤ Pr{let x ← ($ᵗ Digest)}[x = output] + _ := le_add_right le_rfl
                  · rw [ite_eq_right heq, zero_add]
                    exact mul_le_mul' le_rfl (hrest output heq)
              _ = (∑' output : Digest,
                    if output = target hashInput then
                      Pr{let x ← ($ᵗ Digest)}[x = output] else 0) +
                  (∑' output, Pr{let x ← ($ᵗ Digest)}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output)) / digestCard := by
                rw [tsum_add]
                congr 1
                rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
                apply tsum_congr
                intro output
                rw [div_eq_mul_inv, mul_assoc]
              _ ≤ digestCard⁻¹ +
                  (∑' output, Pr{let x ← ($ᵗ Digest)}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output)) / digestCard := by
                gcongr
                rw [← OracleComp.prEvent_eq_tsum_ite]
                exact (uniform_eq_probability (target hashInput)).le
              _ = (1 + ∑' output, Pr{let x ← ($ᵗ Digest)}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output)) / digestCard := by
                rw [ENNReal.add_div, one_div]
              _ = expectedSimulatedQueryCount romImpl
                    (IsRelevantHashQuery relevant)
                    (liftM (OracleWorld.query (.inr hashInput)) >>= next) cache /
                  ((2 ^ digestBits : Nat) : ENNReal) := by
                rw [hcount, ite_eq_left hrelevant]
          · have hcontinue : ∀ output : Digest,
                Pr{let result ← ((simulateQ romImpl (next output)).run
                    (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ candidateOutput = target input] ≤
                  expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output) / digestCard := by
              intro output
              calc
                Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ candidateOutput = target input] ≤
                  Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧
                        (cache.cacheQuery hashInput output) input = none ∧
                        relevant input ∧ candidateOutput = target input] := by
                    apply prEvent_mono_of_support
                    intro result _hresult
                    rintro ⟨input, candidateOutput, hfinal, hinitial,
                      hinputRelevant, htarget⟩
                    have hne : input ≠ hashInput := by
                      intro heq
                      subst input
                      exact hrelevant hinputRelevant
                    exact ⟨input, candidateOutput, hfinal, by
                      rw [QueryCache.cacheQuery_of_ne _ _ hne]
                      exact hinitial, hinputRelevant, htarget⟩
                _ ≤ _ := ih output (cache.cacheQuery hashInput output)
            calc
              ∑' output, Pr{let x ← ($ᵗ Digest)}[x = output] *
                  Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ candidateOutput = target input] ≤
                ∑' output, Pr{let x ← ($ᵗ Digest)}[x = output] *
                  (expectedSimulatedQueryCount romImpl
                    (IsRelevantHashQuery relevant) (next output)
                      (cache.cacheQuery hashInput output) / digestCard) := by
                    apply tsum_le_tsum
                    intro output
                    beta_reduce
                    exact mul_le_mul' le_rfl (hcontinue output)
              _ = (∑' output, Pr{let x ← ($ᵗ Digest)}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output)) / digestCard := by
                rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
                apply tsum_congr
                intro output
                rw [div_eq_mul_inv, mul_assoc]
              _ = expectedSimulatedQueryCount romImpl
                    (IsRelevantHashQuery relevant)
                    (liftM (OracleWorld.query (.inr hashInput)) >>= next) cache /
                  ((2 ^ digestBits : Nat) : ENNReal) := by
                rw [hcount, ite_eq_right hrelevant, zero_add]

omit [Code] in
/-- An adaptive fresh-target collision is charged only to source queries at inputs moved by the
target map. -/
theorem mixed_adaptiveFreshDigestCollisionWith_le_expected_moved
    {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (targetInput : HashInput → HashInput)
    (win : α × QueryCache HashSpec → Prop)
    (hwin : ∀ result ∈ support ((simulateQ romImpl computation).run cache),
      win result → AdaptiveFreshDigestCollisionWith cache result.2 targetInput) :
    Pr{let x ← (simulateQ romImpl computation).run cache}[win x] ≤
      expectedSimulatedQueryCount romImpl
          (IsRelevantHashQuery fun input => targetInput input ≠ input)
        computation cache / ((2 ^ digestBits : Nat) : ENNReal) := by
  let experiment := (simulateQ romImpl computation).run cache
  let target : HashInput → Digest := fun input =>
    CacheView.digestAt cache (targetInput input)
  calc
    Pr{let x ← experiment}[win x] ≤
        Pr{let result ← experiment}[∃ input output,
          result.2 input = some output ∧ cache input = none ∧
            targetInput input ≠ input ∧ output = target input] := by
      apply prEvent_mono_of_support
      intro result hresult hresultWin
      obtain ⟨input, output, targetOutput, houtput, hfresh, htarget, hcollision⟩ :=
        hwin result hresult hresultWin
      have hcacheLe := xmssRom_cache_le computation cache result hresult
      have htargetFinal := hcacheLe htarget
      have hmoved : targetInput input ≠ input := by
        intro heq
        have htargetSelf := htarget
        rw [heq] at htargetSelf
        rw [hfresh] at htargetSelf
        cases htargetSelf
      refine ⟨input, output, houtput, hfresh, hmoved, ?_⟩
      calc
        output = CacheView.digestAt result.2 input :=
          (CacheView.digestAt_eq_of_cache_eq_some houtput).symm
        _ = CacheView.digestAt result.2 (targetInput input) := hcollision
        _ = targetOutput :=
          CacheView.digestAt_eq_of_cache_eq_some htargetFinal
        _ = CacheView.digestAt cache (targetInput input) :=
          (CacheView.digestAt_eq_of_cache_eq_some htarget).symm
    _ ≤ _ := mixed_adaptive_output_fresh_relevant_hit_from_cache_le_expected
      computation (fun input => targetInput input ≠ input) target cache

end Xmss.Generic.RandomOracle
