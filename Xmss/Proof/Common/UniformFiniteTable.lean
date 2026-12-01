import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.Constructions.SampleableType.Measure

open OracleComp OracleSpec

namespace Xmss

def finHeadTailEquiv (α : Type) (count : Nat) :
    (α × (Fin count → α)) ≃ (Fin (count + 1) → α) where
  toFun pair := Fin.cases pair.1 pair.2
  invFun values := (values 0, fun index => values index.succ)
  left_inv pair := by
    apply Prod.ext
    · simp
    · funext index
      simp
  right_inv values := by
    funext index
    cases index using Fin.cases <;> simp

theorem evalDistEq_independent_uniform_pair
    {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] :
    (do
      let left ← $ᵗ α
      let right ← $ᵗ β
      pure (left, right)) =ᵈ ($ᵗ (α × β)) := by
  rw [SampleableType.uniformSample_prod_eq_bind]

theorem evalDist_independent_uniform_pair
    {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [MeasurableSpace (α × β)] :
    𝒟[do
      let left ← $ᵗ α
      let right ← $ᵗ β
      pure (left, right)] =
    𝒟[$ᵗ (α × β)] :=
  evalDistEq_independent_uniform_pair.evalDist_eq

noncomputable def uniformSnocList
    (α : Type) [SampleableType α] : Nat → ProbComp (List α)
  | 0 => pure []
  | count + 1 => do
      let prior ← uniformSnocList α count
      let next ← $ᵗ α
      pure (prior ++ [next])

theorem evalDistEq_uniformSnocList_reverse_drawList
    (α : Type) [SampleableType α] (count : Nat) :
    uniformSnocList α count =ᵈ
      List.reverse <$> OracleComp.drawList ($ᵗ α) count := by
  induction count with
  | zero => simp [uniformSnocList, OracleComp.drawList]
  | succ count ih =>
      calc
        _ =ᵈ (List.reverse <$> OracleComp.drawList ($ᵗ α) count) >>= fun prior =>
            ($ᵗ α) >>= fun next =>
            pure (prior ++ [next]) := ih.bind_left _
        _ = OracleComp.drawList ($ᵗ α) count >>= fun prior =>
            ($ᵗ α) >>= fun next =>
            pure (prior.reverse ++ [next]) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ ($ᵗ α) >>= fun next =>
            OracleComp.drawList ($ᵗ α) count >>= fun prior =>
            pure (prior.reverse ++ [next]) :=
          OracleComp.EvalDistEq.bind_bind_swap _ _ _
        _ = List.reverse <$> OracleComp.drawList ($ᵗ α) (count + 1) := by
          simp [OracleComp.drawList, map_eq_bind_pure_comp, bind_assoc]

theorem evalDist_uniformSnocList_eq_reverse_drawList
    (α : Type) [SampleableType α] (count : Nat) [MeasurableSpace (List α)] :
    𝒟[uniformSnocList α count] =
      𝒟[List.reverse <$> OracleComp.drawList ($ᵗ α) count] :=
  (evalDistEq_uniformSnocList_reverse_drawList α count).evalDist_eq

theorem evalDistEq_drawList_uniform_uniformFunction
    (α : Type) [Fintype α] [SampleableType α] (count : Nat) :
    OracleComp.drawList ($ᵗ α) count =ᵈ List.ofFn <$> ($ᵗ (Fin count → α)) := by
  induction count with
  | zero =>
      have hnil : (List.ofFn : (Fin 0 → α) → List α) = fun _ => [] := by
        funext values
        exact List.ofFn_zero
      rw [hnil]
      exact (OracleComp.EvalDistEq.map_const _ _).symm
  | succ count ih =>
      calc
        _ =ᵈ ($ᵗ α) >>= fun first =>
              (List.ofFn <$> ($ᵗ (Fin count → α))) >>= fun rest =>
              pure (first :: rest) :=
          EvalDistEq.bind_right _ fun _ => ih.bind_left _
        _ = List.ofFn <$> (do
              let first ← $ᵗ α
              let rest ← $ᵗ (Fin count → α)
              pure (finHeadTailEquiv α count (first, rest))) := by
          simp [finHeadTailEquiv, map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ List.ofFn <$> ($ᵗ (Fin (count + 1) → α)) :=
          (SampleableType.evalDistEq_uniformSample_pair_of_bijective
            (f := fun first rest => finHeadTailEquiv α count (first, rest))
            (finHeadTailEquiv α count).bijective).map _

theorem evalDist_drawList_uniform_eq_uniformFunction
    (α : Type) [Fintype α] [SampleableType α] (count : Nat) [MeasurableSpace (List α)] :
    𝒟[OracleComp.drawList ($ᵗ α) count] =
      𝒟[List.ofFn <$> ($ᵗ (Fin count → α))] :=
  (evalDistEq_drawList_uniform_uniformFunction α count).evalDist_eq

noncomputable def finiteTableTapeEquiv
    {ι α : Type} [DecidableEq ι] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order) :
    (ι → α) ≃ (Fin order.length → α) :=
  (Equiv.piCongrLeft (fun _ : ι => α)
    (hnodup.getEquivOfForallMemList order hcover)).symm

noncomputable def finiteTableOfTape
    {ι α : Type} [DecidableEq ι] [Inhabited α] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order)
    (targets : List α) : ι → α :=
  if hlength : targets.length = order.length then
    (finiteTableTapeEquiv order hnodup hcover).symm fun index =>
      targets.get (Fin.cast hlength.symm index)
  else
    default

@[simp]
theorem finiteTableOfTape_map
    {ι α : Type} [DecidableEq ι] [Inhabited α] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order)
    (table : ι → α) :
    finiteTableOfTape order hnodup hcover (order.map table) = table := by
  unfold finiteTableOfTape
  split
  · rename_i hlength
    apply (finiteTableTapeEquiv order hnodup hcover).injective
    rw [(finiteTableTapeEquiv order hnodup hcover).apply_symm_apply]
    funext index
    simp [finiteTableTapeEquiv]
  · rename_i hlength
    exact (hlength (by simp)).elim

end Xmss
