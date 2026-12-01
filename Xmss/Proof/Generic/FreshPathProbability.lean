import Xmss.Proof.Generic.AdaptiveFreshTarget
import Xmss.Proof.Generic.EncodingOracleSimulation
import VCVio.OracleComp.EvalDist.Sum

/-! Exact collision probabilities along a path of separately addressed hash calls. -/

open OracleComp OracleSpec ENNReal

set_option maxRecDepth 1000

namespace Xmss.Generic.RandomOracle

variable [Code]

/-- Follow a sequence of hash addresses, retaining the low digest of each answer. -/
def hashPath (inputs : ℕ → Digest → HashInput) (start : ℕ) : ℕ → Digest → OracleComp HashSpec Digest
  | 0, value => pure value
  | steps + 1, value => do
      let output ← liftM (HashSpec.query (inputs start value))
      hashPath inputs (start + 1) steps (output)

omit [Code] in
theorem hashPath_run_succ (inputs : ℕ → Digest → HashInput) (start steps : ℕ)
    (value : Digest) (cache : QueryCache HashSpec) :
    (simulateQ randomOracle (hashPath inputs start (steps + 1) value)).run cache =
      (randomOracle (inputs start value)).run cache >>= fun result =>
        (simulateQ randomOracle
          (hashPath inputs (start + 1) steps (result.1))).run result.2 := by
  simp only [hashPath, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

omit [Code] in
theorem uniform_ne_probability (target : Digest) :
    Pr{let output ← $ᵗ Digest}[output ≠ target] =
      1 - ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← uniform_eq_probability target]
  exact prEvent_not_eq_one_sub _ (· = target)

omit [Code] in
/-- If the cache contains just the honest input at each path address, a different starting
value misses the honest path with probability `(1 - 2^-128)^steps`. Once the two paths meet,
the cached honest answers keep them together. -/
theorem hashPath_miss_probability (inputs : ℕ → Digest → HashInput) (honest : ℕ → Digest)
    (start steps : ℕ) (value : Digest) (cache : QueryCache HashSpec)
    (hseparate : ∀ i, start ≤ i → i < start + steps →
      ∀ j, start ≤ j → j < start + steps → i ≠ j →
        ∀ left right, inputs i left ≠ inputs j right)
    (hhonest : ∀ i, start ≤ i → i < start + steps →
      ∃ output, cache (inputs i (honest i)) = some output ∧ output = honest (i + 1))
    (hfresh : ∀ i, start ≤ i → i < start + steps →
      ∀ other, other ≠ honest i → cache (inputs i other) = none) :
    Pr{let result ← (simulateQ randomOracle (hashPath inputs start steps value)).run cache}[result.1 ≠ honest (start + steps)] =
      if value = honest start then 0 else (1 - ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) ^ steps := by
  classical
  induction steps generalizing start value cache with
  | zero => simp [hashPath]
  | succ steps ih =>
      rw [hashPath_run_succ]
      have hsep : ∀ i, start + 1 ≤ i → i < start + 1 + steps →
          ∀ j, start + 1 ≤ j → j < start + 1 + steps → i ≠ j →
            ∀ left right, inputs i left ≠ inputs j right := by
        intro i hi hi' j hj hj' hij
        exact hseparate i (by omega) (by omega) j (by omega) (by omega) hij
      by_cases hvalue : value = honest start
      · rw [ite_eq_left hvalue]
        obtain ⟨output, hcached, houtput⟩ := hhonest start le_rfl (by omega)
        rw [hvalue, randomOracle, QueryImpl.withCaching_run_some _ hcached, pure_bind, houtput]
        have h := ih (start + 1) (honest (start + 1)) cache hsep
          (fun i hi hi' => hhonest i (by omega) (by omega))
          (fun i hi hi' => hfresh i (by omega) (by omega))
        simpa only [show start + 1 + steps = start + (steps + 1) by omega,
          ite_eq_left rfl, ite_true] using h
      · rw [ite_eq_right hvalue, randomOracle_run_none_eq_uniformHashOutput _ _
          (hfresh start le_rfl (by omega) value hvalue), uniformHashOutput, bind_map_left]
        have htail (output : Digest) :
            Pr{let result ← ((simulateQ randomOracle
                (hashPath inputs (start + 1) steps (output))).run
                  (cache.cacheQuery (inputs start value) output))}[result.1 ≠ honest (start + (steps + 1))] =
              if output = honest (start + 1) then 0
              else (1 - ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) ^ steps := by
          have h := ih (start + 1) (output)
            (cache.cacheQuery (inputs start value) output) hsep ?_ ?_
          · simpa only [show start + 1 + steps = start + (steps + 1) by omega] using h
          · intro i hi hi'
            obtain ⟨answer, hanswer, htarget⟩ := hhonest i (by omega) (by omega)
            refine ⟨answer, ?_, htarget⟩
            rw [QueryCache.cacheQuery_of_ne]
            · exact hanswer
            · exact hseparate i (by omega) (by omega) start le_rfl (by omega) (by omega) _ _
          · intro i hi hi' other hother
            rw [QueryCache.cacheQuery_of_ne]
            · exact hfresh i (by omega) (by omega) other hother
            · exact hseparate i (by omega) (by omega) start le_rfl (by omega) (by omega) _ _
        rw [OracleComp.prEvent_bind_eq_tsum]
        simp_rw [htail]
        calc
          _ = Pr{let output ← $ᵗ Digest}[output ≠ honest (start + 1)] *
              (1 - ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) ^ steps := by
            rw [OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
            apply tsum_congr
            intro output
            by_cases h : output = honest (start + 1)
            · rw [ite_eq_left h, ite_eq_right (not_not_intro h), mul_zero, zero_mul]
            · rw [ite_eq_right h, ite_eq_left h]
          _ = _ := by rw [uniform_ne_probability, pow_succ]; ac_rfl

omit [Code] in
theorem hashPath_hit_probability (inputs : ℕ → Digest → HashInput) (honest : ℕ → Digest)
    (start steps : ℕ) (value : Digest) (cache : QueryCache HashSpec)
    (hseparate : ∀ i, start ≤ i → i < start + steps →
      ∀ j, start ≤ j → j < start + steps → i ≠ j →
        ∀ left right, inputs i left ≠ inputs j right)
    (hhonest : ∀ i, start ≤ i → i < start + steps →
      ∃ output, cache (inputs i (honest i)) = some output ∧ output = honest (i + 1))
    (hfresh : ∀ i, start ≤ i → i < start + steps →
      ∀ other, other ≠ honest i → cache (inputs i other) = none) :
    Pr{let result ← (simulateQ randomOracle (hashPath inputs start steps value)).run cache}[result.1 = honest (start + steps)] =
      if value = honest start then 1 else 1 - (1 - ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) ^ steps := by
  have hmiss := hashPath_miss_probability inputs honest start steps value cache hseparate hhonest hfresh
  have hnot : Pr{let result ← ((simulateQ randomOracle (hashPath inputs start steps value)).run
        cache)}[result.1 ≠ honest (start + steps)] =
      1 - Pr{let result ← ((simulateQ randomOracle (hashPath inputs start steps value)).run
        cache)}[result.1 = honest (start + steps)] :=
    prEvent_not_eq_one_sub _ _
  rw [hmiss] at hnot
  refine (ENNReal.sub_sub_cancel one_ne_top (prEvent_le_one _)).symm.trans ?_
  rw [← hnot]
  split_ifs <;> simp

/-- Sample a changed starting value and retain it to exclude an unchanged signature. -/
noncomputable def randomHashPath (inputs : ℕ → Digest → HashInput) (start steps : ℕ)
    (cache : QueryCache HashSpec) : ProbComp (Digest × (Digest × QueryCache HashSpec)) := do
  let value ← $ᵗ Digest
  let result ← (simulateQ randomOracle (hashPath inputs start steps value)).run cache
  return (value, result)

omit [Code] in
/-- The first factor excludes an unchanged starting value; the second is the probability
that the altered path meets the honest path during verification. -/
theorem randomHashPath_distinct_hit_probability
    (inputs : ℕ → Digest → HashInput) (honest : ℕ → Digest)
    (start steps : ℕ) (cache : QueryCache HashSpec)
    (hseparate : ∀ i, start ≤ i → i < start + steps →
      ∀ j, start ≤ j → j < start + steps → i ≠ j →
        ∀ left right, inputs i left ≠ inputs j right)
    (hhonest : ∀ i, start ≤ i → i < start + steps →
      ∃ output, cache (inputs i (honest i)) = some output ∧ output = honest (i + 1))
    (hfresh : ∀ i, start ≤ i → i < start + steps →
      ∀ other, other ≠ honest i → cache (inputs i other) = none) :
    Pr{let result ← randomHashPath inputs start steps cache}[result.1 ≠ honest start ∧ result.2.1 = honest (start + steps)] =
      (1 - ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) *
        (1 - (1 - ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) ^ steps) := by
  classical
  unfold randomHashPath
  rw [OracleComp.prEvent_bind_eq_tsum]
  simp only [bind_pure_comp, prEvent_map, Function.comp_def]
  calc
    _ = Pr{let value ← $ᵗ Digest}[value ≠ honest start] *
        (1 - (1 - ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹) ^ steps) := by
      rw [OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro value
      by_cases hvalue : value = honest start
      · rw [ite_eq_right (not_not_intro hvalue), zero_mul]
        exact mul_eq_zero_of_right _ (prEvent_eq_zero_of_forall_not _ _ fun _ hx => hx.1 hvalue)
      · simp only [ne_eq, hvalue, not_false_eq_true, true_and, ite_true]
        rw [hashPath_hit_probability inputs honest start steps value cache hseparate hhonest hfresh,
          ite_eq_right hvalue]
    _ = _ := by rw [uniform_ne_probability]

/-- info: 'Xmss.Generic.RandomOracle.randomHashPath_distinct_hit_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms randomHashPath_distinct_hit_probability

end Xmss.Generic.RandomOracle
