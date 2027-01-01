import FlowAsyncElementsInvoke
import FlowAsyncElementsCollect

/-! A delegated method can change the heap while leaving the
    installation table fixed. Track that frame across ordinary and
    delegated checks independently of the read domain. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open Classes.PrivateGenerator (Table World)
variable {h t u : Store}

variable {w after : World} {evt : Fields.Event} {cmd : PrivateGenerator.Check}

def privateCheck (narrow : Bool) (table : Table) : PrivateGenerator.Check → ProgramStep Fields.Event
  | .ordinary c => observe narrow [] c
  | .delegated req =>
    (delegated table req).bind fun v =>
      let x := v.project req.projection
      require (Harness.same x req.expected) (.done (.same (.primitive x)))

theorem private_check_iff :
    PrivateGenerator.Passed w cmd evt after ↔ after.table = w.table ∧
      Runs machine (privateCheck false w.table cmd) w.heap evt after.heap := by
  constructor
  · intro ok
    cases ok with
    | ordinary valid => exact ⟨rfl,observe_iff.mpr valid⟩
    | @delegated req v post ran result =>
      have same : after.table = w.table := by
        obtain ⟨_,_,_,_,_,_,_,eq⟩ := ran
        exact eq
      refine ⟨same,Runs.bind_iff.mpr ⟨v,after.heap,delegated_iff.mpr ?_,?_⟩⟩
      · have eta : (⟨w.table,after.heap⟩ : World) = after := by rw [← same]
        rw [eta]
        exact ran
      · dsimp only
        rw [require,ite_eq_left ((Harness.same_iff _ _).mpr result),result]
        exact .done
  · obtain ⟨table,h⟩ := w
    obtain ⟨table',t⟩ := after
    rintro ⟨same,run⟩
    change table' = table at same
    subst table'
    cases cmd with
    | ordinary => exact .ordinary (observe_iff.mp run)
    | delegated req =>
      obtain ⟨v,last,ran,done⟩ := Runs.bind_iff.mp run
      dsimp only at done
      rw [require] at done
      split at done
      next accepted =>
        have value := (Harness.same_iff _ _).mp accepted
        cases done
        rw [value]
        exact .delegated (delegated_iff.mp ran) value
      · cases done

theorem private_check_exact :
    PrivateGenerator.step w cmd = some (evt,after) ↔ after.table = w.table ∧
      Runs machine (privateCheck true w.table cmd) w.heap evt after.heap := by
  obtain ⟨table,h⟩ := w
  obtain ⟨table',t⟩ := after
  cases cmd with
  | ordinary c =>
    rw [PrivateGenerator.step]
    constructor
    · intro ok
      obtain ⟨⟨e,u⟩,ran,last⟩ := Fields.splitBind ok
      cases last
      exact ⟨rfl,(observe_exact _ _).mpr ran⟩
    · rintro ⟨same,ran⟩
      change table' = table at same
      subst table'
      exact following ((observe_exact _ _).mp ran) rfl
  | delegated req =>
    change _ ↔ table' = table ∧ Runs machine (privateCheck false table (.delegated req)) h evt t
    rw [← private_check_iff (w:=⟨table,h⟩) (after:=⟨table',t⟩)]
    constructor
    · exact PrivateGenerator.passed
    · intro passed
      cases passed with
      | delegated ran result =>
        rw [PrivateGenerator.step]
        apply following (executed_back ran)
        dsimp only
        rw [ite_eq_left ((Harness.same_iff _ _).mpr result),result]

end JsProof.Test262.AsyncElementsComposition
