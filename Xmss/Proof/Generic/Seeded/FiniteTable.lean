import Xmss.Proof.Generic.Seeded.FreshTable

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

variable (J R : Type) [Fintype J]

noncomputable def finTableEquiv : (Fin (Fintype.card J) → R) ≃ (J → R) where
  toFun values j := values (Fintype.equivFin J j)
  invFun values i := values ((Fintype.equivFin J).symm i)
  left_inv values := by funext i; simp
  right_inv values := by funext j; simp

variable {J R} {D : Type} [DecidableEq D]

noncomputable def cacheTable (cache : QueryCache (D →ₒ R)) (inputs : J → D) (outputs : J → R) :
    QueryCache (D →ₒ R) :=
  cacheFin cache (fun i => inputs ((Fintype.equivFin J).symm i))
    ((finTableEquiv J R).symm outputs)

omit [Code] in
theorem cacheTable_apply (cache : QueryCache (D →ₒ R)) (inputs : J → D)
    (hinj : Function.Injective inputs) (outputs : J → R) (j : J) :
    cacheTable cache inputs outputs (inputs j) = some (outputs j) := by
  have h := cacheFin_apply cache (fun i => inputs ((Fintype.equivFin J).symm i))
    (hinj.comp (Fintype.equivFin J).symm.injective) ((finTableEquiv J R).symm outputs)
    (Fintype.equivFin J j)
  rw [(Fintype.equivFin J).symm_apply_apply] at h
  simpa only [cacheTable, finTableEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply] using h

omit [Code] in
theorem cacheTable_apply_of_not_mem (cache : QueryCache (D →ₒ R)) (inputs : J → D)
    (outputs : J → R) (input : D) (hinput : ∀ j, input ≠ inputs j) :
    cacheTable cache inputs outputs input = cache input :=
  cacheFin_apply_of_not_mem _ _ _ _ (fun _ => hinput _)

noncomputable def queryTable (inputs : J → D) : OracleComp (D →ₒ R) (J → R) :=
  finTableEquiv J R <$> sequenceFin fun i =>
    (liftM ((D →ₒ R).query (inputs ((Fintype.equivFin J).symm i))) : OracleComp (D →ₒ R) R)

variable [SampleableType R] [Fintype R] [SampleableType (J → R)]

omit [Code] in
theorem evalDistEq_queryTable_fresh (inputs : J → D) (hinj : Function.Injective inputs)
    (cache : QueryCache (D →ₒ R)) (hfresh : ∀ j, cache (inputs j) = none) :
    (simulateQ randomOracle (queryTable inputs)).run cache =ᵈ
      (fun outputs => (outputs, cacheTable cache inputs outputs)) <$> ($ᵗ (J → R)) := by
  classical
  rw [queryTable, simulateQ_map, StateT.run_map,
    run_sequenceFin_fresh (fun i => inputs ((Fintype.equivFin J).symm i))
      (fun _ _ h => (Fintype.equivFin J).symm.injective (hinj h)) cache (fun _ => hfresh _)]
  simp only [bind_pure_comp, Functor.map_map]
  calc _ = (fun outputs => (outputs, cacheTable cache inputs outputs)) <$>
        (finTableEquiv J R <$> sequenceFin fun _ => ($ᵗ R : ProbComp R)) := by
          rw [Functor.map_map]
          congr 1
          funext outputs
          simp only [cacheTable, Equiv.symm_apply_apply]
    _ =ᵈ (fun outputs => (outputs, cacheTable cache inputs outputs)) <$>
        (finTableEquiv J R <$> ($ᵗ (Fin (Fintype.card J) → R) : ProbComp _)) :=
          ((evalDistEq_sequenceFin_uniform _).map _).map _
    _ =ᵈ _ :=
          (SampleableType.map_uniformSample_evalDistEq_of_bijective
            (finTableEquiv J R).bijective).map _

omit [Code] in
theorem evalDist_queryTable_fresh [MeasurableSpace ((J → R) × QueryCache (D →ₒ R))]
    (inputs : J → D) (hinj : Function.Injective inputs)
    (cache : QueryCache (D →ₒ R)) (hfresh : ∀ j, cache (inputs j) = none) :
    𝒟[(simulateQ randomOracle (queryTable inputs)).run cache] =
      𝒟[(fun outputs => (outputs, cacheTable cache inputs outputs)) <$> ($ᵗ (J → R))] :=
  (evalDistEq_queryTable_fresh inputs hinj cache hfresh).evalDist_eq

end Xmss.Generic.Seeded
