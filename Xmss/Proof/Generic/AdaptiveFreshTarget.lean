import Xmss.Proof.Generic.HashInputLemmas
import Xmss.Proof.Generic.StatementLemmas
import Xmss.Proof.Generic.Execution
import Xmss.Proof.Generic.IdealStatement
import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
import VCVio.OracleComp.QueryTracking.Unpredictability
import VCVio.OracleComp.Constructions.SampleableType.Measure

open OracleComp ENNReal

namespace Xmss.Generic.RandomOracle

variable [Code]

omit [Code] in
/-- A uniform oracle output equals any fixed digest with probability exactly `2^-128`. -/
theorem uniform_eq_probability (target : Digest) :
    Pr{let output ← $ᵗ Digest}[output = target] =
      ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bitVec]

omit [Code] in
/-- A uniform oracle output lands in a set of `T.card` digests with probability `T.card / 2^128`. -/
theorem uniform_mem_probability (T : Finset Digest) :
    Pr{let output ← $ᵗ Digest}[output ∈ T] =
      T.card / ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
  classical
  rw [SampleableType.prEvent_uniformSample, Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_bitVec]

open OracleSpec

noncomputable local instance : UniformAnswerMeasure HashSpec :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- Each fresh query may select its own target digest without adding an index-set loss. -/
def AdaptiveFreshDigestCollisionWith (initialCache finalCache : QueryCache HashSpec)
    (targetInput : HashInput → HashInput) : Prop :=
  ∃ input output targetOutput,
    finalCache input = some output ∧ initialCache input = none ∧
      initialCache (targetInput input) = some targetOutput ∧
      CacheView.digestAt finalCache input =
        CacheView.digestAt finalCache (targetInput input)

end Xmss.Generic.RandomOracle
