import Lake
open Lake DSL

package «xmss-security» where
  version := v!"0.1.0"
  leanOptions := #[
    -- The generic XMSS proofs are stated for any WOTS code, taken as the class argument `[Code]`
    -- (instantiated by the target-sum and checksummed codes). Core's `concreteInstances` linter
    -- asks for such argument-free class assumptions to become global instances, which would fix
    -- one code for the whole development.
    ⟨`weak.linter.concreteInstances, false⟩
  ]

require VCVio from git "https://github.com/Verified-zkEVM/VCVio.git" @ "bedea5ef31b17635590c18a11accaaf742a4239d"

@[default_target]
lean_lib Xmss

/-- The SLH-DSA development has no root file: every module in the folder belongs to it. -/
@[default_target]
lean_lib «SLH-DSA-SHAKE-128s» where
  globs := #[.submodules `«SLH-DSA-SHAKE-128s»]

/-- Runs the specification on NIST's ACVP vectors: `lake exe slh-dsa-kat`. -/
lean_exe «slh-dsa-kat» where
  root := `«SLH-DSA-SHAKE-128s».Test.Run
