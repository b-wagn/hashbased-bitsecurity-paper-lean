import Xmss.Proof.Generic.RandomizedStatement
import Xmss.Proof.Common.UniformFiniteTable

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

variable {D R : Type} [DecidableEq D]

def cacheFin : {n : Nat} → QueryCache (D →ₒ R) → (Fin n → D) → (Fin n → R) →
    QueryCache (D →ₒ R)
  | 0, cache, _, _ => cache
  | _ + 1, cache, inputs, outputs =>
      cacheFin (cache.cacheQuery (inputs 0) (outputs 0))
        (fun i => inputs i.succ) (fun i => outputs i.succ)

omit [Code] in
theorem cacheFin_apply_of_not_mem {n : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin n → D) (outputs : Fin n → R) (input : D)
    (hinput : ∀ i, input ≠ inputs i) : cacheFin cache inputs outputs input = cache input := by
  induction n generalizing cache with
  | zero => rfl
  | succ n ih =>
      rw [cacheFin, ih _ _ _ (fun i => hinput i.succ)]
      exact QueryCache.cacheQuery_of_ne cache (outputs 0) (hinput 0)

omit [Code] in
theorem cacheFin_apply {n : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin n → D) (hinj : Function.Injective inputs) (outputs : Fin n → R) (i : Fin n) :
    cacheFin cache inputs outputs (inputs i) = some (outputs i) := by
  induction n generalizing cache with
  | zero => exact i.elim0
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          rw [cacheFin, cacheFin_apply_of_not_mem]
          · exact QueryCache.cacheQuery_self _ _ _
          · intro j h
            have := hinj h
            exact Fin.succ_ne_zero j this.symm
      | succ i =>
          exact ih _ _ (fun _ _ h => Fin.succ_injective _ (hinj h)) _ i

variable [SampleableType R]

omit [Code] in
/-- Distinct fresh inputs give independent full outputs and the cache that records them. -/
theorem run_sequenceFin_fresh {n : Nat} (inputs : Fin n → D)
    (hinj : Function.Injective inputs) (cache : QueryCache (D →ₒ R))
    (hfresh : ∀ i, cache (inputs i) = none) :
    (simulateQ randomOracle (sequenceFin fun i =>
      (liftM ((D →ₒ R).query (inputs i)) : OracleComp (D →ₒ R) R))).run cache =
      (do
        let outputs ← sequenceFin fun _ : Fin n => ($ᵗ R : ProbComp R)
        pure (outputs, cacheFin cache inputs outputs)) := by
  induction n generalizing cache with
  | zero => simp only [sequenceFin, simulateQ_pure, StateT.run_pure, pure_bind, cacheFin]
  | succ n ih =>
      simp only [sequenceFin, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [QueryImpl.withCaching_run_none _ (hfresh 0)]
      simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bind_pure_comp, map_bind]
      change (($ᵗ R) >>= _) = (($ᵗ R) >>= _)
      apply bind_congr
      intro head
      have htail : ∀ i : Fin n, (cache.cacheQuery (inputs 0) head) (inputs i.succ) = none := by
        intro i
        rw [QueryCache.cacheQuery_of_ne]
        · exact hfresh i.succ
        · intro h
          exact Fin.succ_ne_zero i (hinj h)
      rw [ih (fun i => inputs i.succ) (fun _ _ h => Fin.succ_injective _ (hinj h)) _ htail]
      simp only [bind_pure_comp, Functor.map_map, cacheFin]
      rfl

def cacheRows : {rows cols : Nat} → QueryCache (D →ₒ R) → (Fin rows → Fin cols → D) →
    (Fin rows → Fin cols → R) → QueryCache (D →ₒ R)
  | 0, _, cache, _, _ => cache
  | _ + 1, _, cache, inputs, outputs =>
      cacheRows (cacheFin cache (inputs 0) (outputs 0))
        (fun i => inputs i.succ) (fun i => outputs i.succ)

omit [SampleableType R] in
omit [Code] in
theorem cacheRows_apply_of_not_mem {rows cols : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin rows → Fin cols → D) (outputs : Fin rows → Fin cols → R) (input : D)
    (hinput : ∀ i j, input ≠ inputs i j) : cacheRows cache inputs outputs input = cache input := by
  induction rows generalizing cache with
  | zero => rfl
  | succ rows ih =>
      rw [cacheRows, ih _ _ _ (fun i j => hinput i.succ j)]
      exact cacheFin_apply_of_not_mem _ _ _ _ (hinput 0)

omit [Code] in
/-- The row-major version used by the leaf index and chain loops in XMSS key generation. -/
theorem run_sequenceFin_rows_fresh {rows cols : Nat} (inputs : Fin rows → Fin cols → D)
    (hinj : ∀ i j i' j', inputs i j = inputs i' j' → i = i' ∧ j = j')
    (cache : QueryCache (D →ₒ R)) (hfresh : ∀ i j, cache (inputs i j) = none) :
    (simulateQ randomOracle (sequenceFin fun i => sequenceFin fun j =>
      (liftM ((D →ₒ R).query (inputs i j)) : OracleComp (D →ₒ R) R))).run cache =
      (do
        let outputs ← sequenceFin fun _ : Fin rows =>
          sequenceFin fun _ : Fin cols => ($ᵗ R : ProbComp R)
        pure (outputs, cacheRows cache inputs outputs)) := by
  induction rows generalizing cache with
  | zero => simp only [sequenceFin, simulateQ_pure, StateT.run_pure, pure_bind, cacheRows]
  | succ rows ih =>
      simp only [sequenceFin]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
      rw [run_sequenceFin_fresh (inputs 0) (fun _ _ h => (hinj 0 _ 0 _ h).2) cache (hfresh 0)]
      simp only [bind_pure_comp, bind_map_left, map_bind]
      apply bind_congr
      intro head
      have htail : ∀ i : Fin rows, ∀ j : Fin cols,
          cacheFin cache (inputs 0) head (inputs i.succ j) = none := by
        intro i j
        rw [cacheFin_apply_of_not_mem]
        · exact hfresh i.succ j
        · intro k h
          exact Fin.succ_ne_zero i (hinj i.succ j 0 k h).1
      rw [ih (fun i => inputs i.succ)
        (fun i j i' j' h => ⟨Fin.succ_injective _ (hinj i.succ j i'.succ j' h).1,
          (hinj i.succ j i'.succ j' h).2⟩) _ htail]
      simp only [bind_pure_comp, Functor.map_map, cacheRows]
      rfl

omit [Code] in
theorem evalDistEq_sequenceFin_congr {A : Type} {n : Nat}
    (left right : Fin n → ProbComp A) (h : ∀ i, left i =ᵈ right i) :
    sequenceFin left =ᵈ sequenceFin right := by
  induction n with
  | zero => exact EvalDistEq.refl _
  | succ n ih =>
      simp only [sequenceFin]
      exact ((h 0).bind_left _).trans
        (EvalDistEq.bind_right _ fun _ => (ih _ _ fun i => h i.succ).bind_left _)

omit [Code] in
theorem evalDistEq_sequenceFin_uniform [Fintype R] (n : Nat) :
    sequenceFin (fun _ : Fin n => ($ᵗ R : ProbComp R)) =ᵈ ($ᵗ (Fin n → R)) := by
  induction n with
  | zero =>
      have hconst : (fun _ : Fin 0 → R => (Fin.elim0 : Fin 0 → R)) = id :=
        funext fun _ => funext fun i => i.elim0
      have h := (EvalDistEq.map_const ($ᵗ (Fin 0 → R) : ProbComp _) (Fin.elim0 : Fin 0 → R)).symm
      rwa [hconst, id_map] at h
  | succ n ih =>
      calc
        _ =ᵈ (do
            let head ← $ᵗ R
            let tail ← $ᵗ (Fin n → R)
            pure (finHeadTailEquiv R n (head, tail)) : ProbComp _) :=
          EvalDistEq.bind_right _ fun _ => ih.bind_left _
        _ =ᵈ _ := SampleableType.evalDistEq_uniformSample_pair_of_bijective
          (f := fun head tail => finHeadTailEquiv R n (head, tail)) (finHeadTailEquiv R n).bijective

omit [Code] in
theorem evalDist_sequenceFin_uniform [Fintype R] (n : Nat) [MeasurableSpace (Fin n → R)] :
    𝒟[sequenceFin fun _ : Fin n => ($ᵗ R : ProbComp R)] = 𝒟[$ᵗ (Fin n → R)] :=
  (evalDistEq_sequenceFin_uniform n).evalDist_eq

end Xmss.Generic.Seeded
