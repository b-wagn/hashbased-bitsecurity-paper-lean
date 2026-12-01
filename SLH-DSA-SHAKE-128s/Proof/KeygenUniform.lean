import «SLH-DSA-SHAKE-128s».Proof.KeygenFresh
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! Distribution of the actual public key under the initially empty shared oracle. -/

open OracleComp OracleSpec ENNReal

namespace SlhDsaSecurity.KeygenUniform

/-- The first coordinate of a uniform pair is a uniform draw. -/
theorem map_fst_uniformSample {α β : Type} [SampleableType α] [SampleableType β] :
    (Prod.fst <$> ($ᵗ (α × β) : ProbComp (α × β))) =ᵈ ($ᵗ α : ProbComp α) :=
  EvalDistEq.of_forall_prEvent_eq fun p => by
    rw [prEvent_map]
    exact SampleableType.prEvent_uniformSample_fst p

def splitOutput (output : HashOutput) : Digest × BitVec 112 :=
  (Hashing.truncate output, output.extractLsb' 0 112)

theorem splitOutput_bijective : Function.Bijective splitOutput := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro left right h
    have hleft : Hashing.truncate left ++ left.extractLsb' 0 112 = left :=
      BitVec.extractLsb'_append_extractLsb'
    have hright : Hashing.truncate right ++ right.extractLsb' 0 112 = right :=
      BitVec.extractLsb'_append_extractLsb'
    rw [← hleft, ← hright]
    exact congrArg₂ HAppend.hAppend (congrArg Prod.fst h) (congrArg Prod.snd h)
  · norm_num [HashOutput, Digest, messageDigestBytes, n, Fintype.card_prod, Fintype.card_bitVec]

theorem truncate_uniform :
    (Hashing.truncate <$> ($ᵗ HashOutput : ProbComp HashOutput)) =ᵈ
      ($ᵗ Digest : ProbComp Digest) := by
  have hmap : Hashing.truncate <$> ($ᵗ HashOutput : ProbComp HashOutput) =
      Prod.fst <$> (splitOutput <$> ($ᵗ HashOutput : ProbComp HashOutput)) := by
    simp [Functor.map_map, splitOutput]
  rw [hmap]
  exact ((SampleableType.map_uniformSample_evalDistEq_of_bijective
    splitOutput_bijective).map Prod.fst).trans map_fst_uniformSample

attribute [local irreducible] Scheme.keygenInternal

end SlhDsaSecurity.KeygenUniform
