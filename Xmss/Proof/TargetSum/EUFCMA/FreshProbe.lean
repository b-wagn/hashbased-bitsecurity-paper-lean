import Xmss.Proof.TargetSum.EUFCMA.FreshAcceptancePrefix
import Xmss.Proof.TargetSum.Direct.DecidingAcceptedProbe
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! The terminal deciding probe is needed only for a fresh, accepted encoding.
Its expected cost is the probability of that event in the public experiment. -/

open OracleComp OracleSpec ENNReal

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA
open Xmss.EUFCMA

open Hashing Wots Merkle Verify Xmss.TargetSum.Keygen Xmss.Generic.Keygen Xmss.TargetSum.Signing Xmss.Generic.Signing CappedExecution Deciding FirstLaneOracleSimulation

def PublicFreshAccepted (key : CappedExecution.ProgrammedGlobalChainKeygenView)
    (result : Forgery × CappedExecution.GlobalDirectTracedState) : Prop :=
  ¬ Unforgeability.SigningTranscript.ContainsRequest result.2.attackerTrace.toSigningLog result.1 ∧
    (Deciding.forgedEncoding result.2.causalState.cache key.secretKey.parameter result.1).isSome

noncomputable instance (key : CappedExecution.ProgrammedGlobalChainKeygenView) : DecidablePred (PublicFreshAccepted key) :=
  Classical.decPred _

def FreshPrefixFirstLaneEvent (key : CappedExecution.ProgrammedGlobalChainKeygenView)
    (result : Forgery × CappedExecution.SourceExactTracedState) : Prop :=
  Deciding.PrefixFirstLaneEvent key result ∧ SourcePrefixFreshAccepted key result

noncomputable def publicFreshPrefixProbeExecution (fuel : ℕ) (adversary : Adversary)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView) :
    OracleComp CappedExecution.GlobalFirstLaneWorld (Forgery × CappedExecution.GlobalDirectTracedState) := do
  let result ← FirstLaneOracleSimulation.enforceHazardBound fuel (Deciding.publicPrefixExecution adversary key)
  if PublicFreshAccepted key result then
    let _ ← Deciding.publicDecidingProbe result.1.epoch
      (Deciding.signedEncoding result.2.causalState.cache key.secretKey.parameter
        result.2.attackerTrace.toSigningLog result.1.epoch)
      (Deciding.prefixProbeEncoding result.2.causalState.cache key.secretKey.parameter result.1)
      result.1.signature.chainValue
    pure result
  else pure result

noncomputable def appendFreshPrefixProbe (fuel : ℕ) (base : CappedExecution.GlobalChainValueIndex → Digest)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView)
    (result : (Forgery × CappedExecution.GlobalDirectTracedState) × FirstLaneOracleSimulation.ActionTrace CappedExecution.GlobalChainValueIndex) :
    (Forgery × CappedExecution.GlobalDirectTracedState) × FirstLaneOracleSimulation.ActionTrace CappedExecution.GlobalChainValueIndex :=
  if PublicFreshAccepted key result.1 then
    Deciding.appendPrefixProbe base key (result.1, FirstLaneOracleSimulation.enforceHazardTrace fuel result.2)
  else (result.1, FirstLaneOracleSimulation.enforceHazardTrace fuel result.2)

theorem publicFreshPrefixProbeExecution_eager (fuel : ℕ) (adversary : Adversary)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView) (base : CappedExecution.GlobalChainValueIndex → Digest) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base) (publicFreshPrefixProbeExecution fuel adversary key)).run =
      appendFreshPrefixProbe fuel base key <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base) (Deciding.publicPrefixExecution adversary key)).run := by
  unfold publicFreshPrefixProbeExecution
  simp only [simulateQ_bind, WriterT.run_bind']
  rw [FirstLaneOracleSimulation.simulate_eagerTrace_enforceHazardBound]
  simp only [bind_map_left]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun result => ?_
  by_cases haccepted : PublicFreshAccepted key result.1
  · simp only [haccepted, ite_true, simulateQ_bind, WriterT.run_bind', Deciding.publicDecidingProbe_eager,
      pure_bind, simulateQ_pure, WriterT.run_pure', map_pure]
    simp [appendFreshPrefixProbe, haccepted, Deciding.appendPrefixProbe, Deciding.prefixProbeResult, Prod.map]
  · simp [haccepted, appendFreshPrefixProbe, simulateQ_pure, Prod.map]

theorem hazardCount_appendFreshPrefixProbe (fuel : ℕ) (base : CappedExecution.GlobalChainValueIndex → Digest)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView)
    (result : (Forgery × CappedExecution.GlobalDirectTracedState) × FirstLaneOracleSimulation.ActionTrace CappedExecution.GlobalChainValueIndex) :
    FirstLaneOracleSimulation.hazardCount (appendFreshPrefixProbe fuel base key result).2 =
      min fuel (FirstLaneOracleSimulation.hazardCount result.2) + if PublicFreshAccepted key result.1 then 1 else 0 := by
  unfold appendFreshPrefixProbe
  split <;> simp_all [Deciding.appendPrefixProbe, Deciding.prefixProbeResult, FirstLaneOracleSimulation.hazardCount_append,
    Deciding.decidingProbeResult_hazardCount, hazardCount_enforceHazardTrace]

theorem hazardCount_appendFreshPrefixProbe_le (fuel : ℕ) (base : CappedExecution.GlobalChainValueIndex → Digest)
    (key : CappedExecution.ProgrammedGlobalChainKeygenView)
    (result : (Forgery × CappedExecution.GlobalDirectTracedState) × FirstLaneOracleSimulation.ActionTrace CappedExecution.GlobalChainValueIndex) :
    FirstLaneOracleSimulation.hazardCount (appendFreshPrefixProbe fuel base key result).2 ≤ fuel + 1 := by
  rw [hazardCount_appendFreshPrefixProbe]
  split_ifs <;> omega

def CoupledPrefixFreshAccepted
    (result : Deciding.BaseKey × ((Forgery × CappedExecution.GlobalDirectTracedState) × FirstLaneOracleSimulation.ActionTrace CappedExecution.GlobalChainValueIndex)) : Prop :=
  PublicFreshAccepted result.1.1 result.2.1

def CoupledFreshProbedHit (fuel : ℕ)
    (result : Deciding.BaseKey × ((Forgery × CappedExecution.GlobalDirectTracedState) × FirstLaneOracleSimulation.ActionTrace CappedExecution.GlobalChainValueIndex)) : Prop :=
  FirstLaneOracleSimulation.CombinedHit result.1.2 (appendFreshPrefixProbe fuel result.1.2 result.1.1 result.2).2

theorem coupledFreshPrefixProbe_eq_map (fuel : ℕ) (adversary : Adversary) :
    Deciding.coupledFirstLaneProgram (publicFreshPrefixProbeExecution fuel adversary) =
      (fun result => (result.1, appendFreshPrefixProbe fuel result.1.2 result.1.1 result.2)) <$>
        Deciding.coupledFirstLaneProgram (Deciding.publicPrefixExecution adversary) := by
  unfold Deciding.coupledFirstLaneProgram
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  apply bind_congr
  intro key
  rw [publicFreshPrefixProbeExecution_eager]
  simp only [bind_map_left]

theorem expectedCoupledHazards_freshProbe_eq (fuel : ℕ) (adversary : Adversary) :
    expectedCoupledHazards (fuel + 1) (publicFreshPrefixProbeExecution fuel adversary) =
      expectedCoupledHazards fuel (Deciding.publicPrefixExecution adversary) +
        Pr{let x ← Deciding.coupledFirstLaneProgram (Deciding.publicPrefixExecution adversary)}[CoupledPrefixFreshAccepted x] := by
  classical
  unfold expectedCoupledHazards
  rw [coupledFreshPrefixProbe_eq_map, OracleComp.tsum_prEvent_map_mul]
  have hweight (result : Deciding.BaseKey ×
      ((Forgery × CappedExecution.GlobalDirectTracedState) × FirstLaneOracleSimulation.ActionTrace CappedExecution.GlobalChainValueIndex)) :
      ((min (fuel + 1) (FirstLaneOracleSimulation.hazardCount (appendFreshPrefixProbe fuel result.1.2 result.1.1 result.2).2) : ℕ) : ℝ≥0∞) =
        ((min fuel (FirstLaneOracleSimulation.hazardCount result.2.2) : ℕ) : ℝ≥0∞) + if CoupledPrefixFreshAccepted result then 1 else 0 := by
    rw [min_eq_right (hazardCount_appendFreshPrefixProbe_le fuel _ _ _),
      hazardCount_appendFreshPrefixProbe, Nat.cast_add]
    by_cases haccepted : CoupledPrefixFreshAccepted result <;> simp_all [CoupledPrefixFreshAccepted]
  simp_rw [hweight, mul_add]
  rw [tsum_add]
  congr 1
  rw [OracleComp.prEvent_eq_tsum_ite]
  apply tsum_congr
  intro result
  split_ifs <;> simp

theorem coupledFreshProbedHit_probability_le (adversary : Adversary) (D : ℕ) :
    Pr{let x ← Deciding.coupledFirstLaneProgram (Deciding.publicPrefixExecution adversary)}[(CoupledFreshProbedHit D) x] ≤
      (D : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) + ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ *
        Pr{let x ← Deciding.coupledFirstLaneProgram (Deciding.publicPrefixExecution adversary)}[CoupledPrefixFreshAccepted x] := by
  have hhit : Pr{let x ← Deciding.coupledFirstLaneProgram (Deciding.publicPrefixExecution adversary)}[(CoupledFreshProbedHit D) x] =
      Pr{let result ← Deciding.coupledFirstLaneProgram (publicFreshPrefixProbeExecution D adversary)}[FirstLaneOracleSimulation.CombinedHit result.1.2 (FirstLaneOracleSimulation.enforceHazardTrace (D + 1) result.2.2)] := by
    rw [coupledFreshPrefixProbe_eq_map, prEvent_map]
    refine prEvent_congr _ _ _ fun result => ?_
    rw [FirstLaneOracleSimulation.enforceHazardTrace_eq_self_of_count_le _ _ (hazardCount_appendFreshPrefixProbe_le D _ _ _)]
    rfl
  rw [hhit]
  apply (coupled_enforcedHit_probability_le_expected (D + 1) _).trans
  rw [expectedCoupledHazards_freshProbe_eq, mul_add]
  apply add_le_add _ le_rfl
  simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul' (le_refl (((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹))
    (expectedCoupledHazards_le D (Deciding.publicPrefixExecution adversary))

/-- info: 'Xmss.TargetSum.EUFCMA.coupledFreshProbedHit_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coupledFreshProbedHit_probability_le

end Xmss.TargetSum.EUFCMA
