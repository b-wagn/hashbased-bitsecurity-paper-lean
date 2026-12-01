import Xmss.Proof.TargetSum.EUFCMA.RequestsExpected
import Xmss.Proof.TargetSum.Code
import Xmss.Proof.TargetSum.EncodingProbability

/-! Stop before the last charged query on a branch with no relevant activity.
Events requiring activity retain their probability: after that last query the
shared budget leaves no opportunity to create activity. -/

open OracleComp OracleSpec ENNReal
open scoped Classical

set_option backward.isDefEq.respectTransparency false

open Xmss.Generic

namespace Xmss.TargetSum.EUFCMA.Requests
open Xmss.EUFCMA

noncomputable def stopInactive {α : Type} (activity : (OracleWorld + SigningSpec).Domain → Bool)
    (budget : ℕ) (active : Bool) (fallback : α)
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    OracleComp (OracleWorld + SigningSpec) α :=
  OracleComp.recOn computation (fun value _ _ => pure value)
    (fun input _ next budget active =>
      if budget = 1 ∧ active = false ∧ IsCharged input ∧ activity input = false then pure fallback
      else liftM ((OracleWorld + SigningSpec).query input) >>= fun answer =>
        next answer (if IsCharged input then budget - 1 else budget) (active || activity input)) budget active

@[simp] theorem stopInactive_pure {α : Type} (activity) (budget : ℕ) (active : Bool)
    (fallback value : α) : stopInactive activity budget active fallback (pure value) = pure value := rfl

theorem stopInactive_query_bind {α : Type} (activity) (budget : ℕ) (active : Bool) (fallback : α)
    (input : (OracleWorld + SigningSpec).Domain)
    (next : (OracleWorld + SigningSpec).Range input → OracleComp (OracleWorld + SigningSpec) α) :
    stopInactive activity budget active fallback (liftM ((OracleWorld + SigningSpec).query input) >>= next) =
      if budget = 1 ∧ active = false ∧ IsCharged input ∧ activity input = false then pure fallback
      else liftM ((OracleWorld + SigningSpec).query input) >>= fun answer =>
        stopInactive activity (if IsCharged input then budget - 1 else budget) (active || activity input)
          fallback (next answer) := rfl

theorem stopInactive_isQueryBound {α : Type} (activity) (budget : ℕ) (active : Bool) (fallback : α)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (hbound : computation.IsQueryBoundP IsCharged budget) :
    (stopInactive activity budget active fallback computation).IsQueryBoundP IsCharged budget := by
  induction computation using OracleComp.inductionOn generalizing budget active with
  | pure value => simp
  | query_bind input next ih =>
      rw [stopInactive_query_bind]
      split
      · simp
      · rw [isQueryBoundP_query_bind_iff] at hbound ⊢
        exact ⟨hbound.1, fun answer => ih answer _ _ (hbound.2 answer)⟩

theorem zero_budget_preserves_activity {α State : Type}
    (impl : QueryImpl (OracleWorld + SigningSpec) (StateT State ProbComp))
    (activity : (OracleWorld + SigningSpec).Domain → Bool)
    (hcharged : ∀ input, activity input = true → IsCharged input)
    (active : State → Bool)
    (hstep : ∀ input state result, result ∈ support ((impl input).run state) →
      active result.2 = (active state || activity input))
    (computation : OracleComp (OracleWorld + SigningSpec) α) (state : State)
    (hbound : computation.IsQueryBoundP IsCharged 0)
    (result : α × State) (hresult : result ∈ support ((simulateQ impl computation).run state)) :
    active result.2 = active state := by
  induction computation using OracleComp.inductionOn generalizing state result with
  | pure value =>
      simpa only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] using hresult ▸ rfl
  | query_bind input next ih =>
      rw [isQueryBoundP_query_bind_iff] at hbound
      have hnot : ¬IsCharged input := hbound.1.resolve_right (by omega)
      have hinactive : activity input = false := Bool.eq_false_iff.mpr (fun h => hnot (hcharged input h))
      rw [Direct.run_simulateQ_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨head, hhead, htail⟩ := hresult
      rw [ih head.1 head.2 (by simpa only [if_neg hnot, Nat.sub_zero] using hbound.2 head.1) result htail,
        hstep input state head hhead, hinactive, Bool.or_false]

theorem probEvent_stopInactive_eq {α State : Type}
    (impl : QueryImpl (OracleWorld + SigningSpec) (StateT State ProbComp))
    (activity : (OracleWorld + SigningSpec).Domain → Bool)
    (hcharged : ∀ input, activity input = true → IsCharged input)
    (active : State → Bool)
    (hstep : ∀ input state result, result ∈ support ((impl input).run state) →
      active result.2 = (active state || activity input))
    (event : α × State → Prop) (hgate : ∀ result, event result → active result.2 = true)
    (fallback : α) (computation : OracleComp (OracleWorld + SigningSpec) α) (budget : ℕ) (state : State)
    (hbound : computation.IsQueryBoundP IsCharged budget) :
    Pr{let x ← (simulateQ impl (stopInactive activity budget (active state) fallback computation)).run state}[event x] =
      Pr{let x ← (simulateQ impl computation).run state}[event x] := by
  induction computation using OracleComp.inductionOn generalizing budget state with
  | pure value => rfl
  | query_bind input next ih =>
      rw [isQueryBoundP_query_bind_iff] at hbound
      rw [stopInactive_query_bind]
      split
      · rename_i hcut
        obtain ⟨rfl, hinactive, hinput, hactivity⟩ := hcut
        have hzero : Pr{let x ← ((simulateQ impl
            (liftM ((OracleWorld + SigningSpec).query input) >>= next)).run state)}[event x] = 0 := by
          apply probEvent_eq_zero
          intro result hresult hevent
          rw [Direct.run_simulateQ_query_bind, mem_support_bind_iff] at hresult
          obtain ⟨head, hhead, htail⟩ := hresult
          have hfinal := zero_budget_preserves_activity impl activity hcharged active hstep (next head.1) head.2
            (by simpa only [if_pos hinput, Nat.sub_self] using hbound.2 head.1) result htail
          rw [hstep input state head hhead, hinactive, hactivity] at hfinal
          have := hgate result hevent
          simp_all
        rw [hzero]
        apply probEvent_eq_zero
        intro result hresult hevent
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
        subst result
        have := hgate (fallback, state) hevent
        simp_all
      · rw [Direct.run_simulateQ_query_bind, Direct.run_simulateQ_query_bind,
          OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
        apply tsum_congr
        intro head
        by_cases hhead : head ∈ support ((impl input).run state)
        · rw [← hstep input state head hhead, ih head.1 _ head.2 (hbound.2 head.1)]
        · rw [(prEvent_eq_zero_of_not_mem_support _) hhead, zero_mul, zero_mul]

/-- info: 'Xmss.TargetSum.EUFCMA.Requests.probEvent_stopInactive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probEvent_stopInactive_eq

end Xmss.TargetSum.EUFCMA.Requests
