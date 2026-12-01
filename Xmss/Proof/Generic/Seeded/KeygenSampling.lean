import Xmss.Proof.Generic.Seeded.KeygenExpansion

open OracleComp OracleSpec

namespace Xmss.Generic.Seeded

variable [Code]

set_option maxRecDepth 4096

omit [Code] in
theorem evalDist_samplePublicParameter : 𝒟[Keygen.samplePublicParameter] = 𝒟[$ᵗ Digest] := by
  unfold Keygen.samplePublicParameter
  rfl

theorem evalDist_sampleSecret : 𝒟[Keygen.sampleSecret] = 𝒟[$ᵗ ChainSecrets] := by
  unfold Keygen.sampleSecret
  exact SampleableType.evalDist_uniformSample_inst_irrel _ _

end Xmss.Generic.Seeded
