import Xmss.Proof.Generic.CacheAgreement
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability
/-! A collision created only by divergent executions can pay for its own
acceptance charge. Keep both event transfers in the same coupling to cancel it. -/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace Xmss.TargetSum

open MeasureTheory in
theorem accepted_event_weighted_probability_le_of_relTriple {α β : Type}
    {source : ProbComp α} {target : ProbComp β}
    (win accepted : α → Prop) (probe hit : β → Prop) (rate : ℝ≥0∞) (hrate : rate ≤ 1)
    (hrel : RelTriple source target (fun left right =>
      (win left → accepted left ∧ hit right) ∧ (probe right → accepted left ∨ hit right))) :
    Pr{let x ← source}[win x] + rate * Pr{let x ← target}[probe x] ≤
      rate * Pr{let x ← source}[accepted x] + Pr{let x ← target}[hit x] := by
  classical
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  obtain ⟨coupling, hcoupling⟩ := relTriple_iff_relWP.1 hrel
  have hleft (event : α → Prop) :
      Pr{let x ← source}[event x] = coupling.joint (Prod.fst ⁻¹' {a | event a}) := by
    rw [prEvent_eq_evalDist_of_discrete]
    exact (congrArg (fun μ : Measure α => μ {a | event a}) coupling.isCoupling.fst_eq).symm.trans
      (Measure.fst_apply MeasurableSet.of_discrete)
  have hright (event : β → Prop) :
      Pr{let x ← target}[event x] = coupling.joint (Prod.snd ⁻¹' {b | event b}) := by
    rw [prEvent_eq_evalDist_of_discrete]
    exact (congrArg (fun μ : Measure β => μ {b | event b}) coupling.isCoupling.snd_eq).symm.trans
      (Measure.snd_apply MeasurableSet.of_discrete)
  have hfst (event : α → Prop) : MeasurableSet (Prod.fst ⁻¹' {a | event a} : Set (α × β)) :=
    measurable_fst MeasurableSet.of_discrete
  have hsnd (event : β → Prop) : MeasurableSet (Prod.snd ⁻¹' {b | event b} : Set (α × β)) :=
    measurable_snd MeasurableSet.of_discrete
  rw [hleft win, hleft accepted, hright probe, hright hit,
    ← lintegral_indicator_one (hfst win), ← lintegral_indicator_one (hfst accepted),
    ← lintegral_indicator_one (hsnd probe), ← lintegral_indicator_one (hsnd hit),
    ← lintegral_const_mul _ (measurable_one.indicator (hsnd probe)),
    ← lintegral_const_mul _ (measurable_one.indicator (hfst accepted)),
    ← lintegral_add_left (measurable_one.indicator (hfst win)),
    ← lintegral_add_left ((measurable_one.indicator (hfst accepted)).const_mul rate)]
  refine lintegral_mono_ae (hcoupling.mono fun pair hpair => ?_)
  obtain ⟨hwinPost, hprobePost⟩ := hpair
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply]
  by_cases hwin : win pair.1
  · obtain ⟨haccepted, hhit⟩ := hwinPost hwin
    by_cases hprobe : probe pair.2 <;>
      simp only [hwin, haccepted, hhit, hprobe, ↓reduceIte, mul_one, mul_zero, add_zero]
    · exact (add_comm _ _).le
    · exact le_add_left le_rfl
  · by_cases hprobe : probe pair.2
    · by_cases haccepted : accepted pair.1
      · by_cases hhit : hit pair.2 <;>
          simp only [hwin, haccepted, hprobe, hhit, ↓reduceIte, mul_one, zero_add, add_zero,
            le_refl]
        exact le_add_right le_rfl
      · have hhit := (hprobePost hprobe).resolve_left haccepted
        simp only [hwin, haccepted, hprobe, hhit, ↓reduceIte, mul_one, mul_zero, zero_add]
        exact hrate
    · simp only [hwin, hprobe, ↓reduceIte, mul_zero, add_zero]
      exact zero_le

theorem accepted_event_probability_le_of_relTriple {α β : Type}
    {source : ProbComp α} {target : ProbComp β}
    (win accepted : α → Prop) (probe hit : β → Prop) (rate bound : ℝ≥0∞) (hrate : rate ≤ 1)
    (hrel : RelTriple source target (fun left right =>
      (win left → accepted left ∧ hit right) ∧ (probe right → accepted left ∨ hit right)))
    (hhit : Pr{let x ← target}[hit x] ≤ bound + rate * Pr{let x ← target}[probe x]) :
    Pr{let x ← source}[win x] ≤ bound + rate * Pr{let x ← source}[accepted x] := by
  have h := (accepted_event_weighted_probability_le_of_relTriple win accepted probe hit rate hrate hrel).trans
    (add_le_add le_rfl hhit)
  rw [← add_assoc, add_comm (rate * Pr{let x ← source}[accepted x]) bound] at h
  exact (ENNReal.add_le_add_iff_right (by
    exact mul_ne_top (ne_top_of_le_ne_top (by norm_num) hrate) (prEvent_ne_top _))).mp h

/-- info: 'Xmss.TargetSum.accepted_event_probability_le_of_relTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_event_probability_le_of_relTriple

end Xmss.TargetSum
