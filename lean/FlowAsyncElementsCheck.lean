import FlowAsyncElementsValue
import FlowAsyncElementsProbe

/-! SameValue expressions are ordered, with the right side evaluated
    in the post-state of the left side. Own checks and helper probes
    retain the event produced at that precise point in the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

variable {h t u : Store}

variable {env : Fields.Env} {cmd : Fields.Check} {evt : Fields.Event}

def observe (narrow : Bool) (env : Fields.Env) : Fields.Check → ProgramStep Fields.Event
  | .same left right =>
    (expression narrow env left).bind fun x =>
    (expression narrow env right).bind fun y =>
      require (Properties.same x y) (.done (.same x))
  | .own r expected =>
    fetch (r.present env) fun hit => require (hit = expected) (.done (.own hit))
  | .property p => (probe env p).bind fun old => .done (.property old p.enumerable)

theorem observe_iff :
    Runs machine (observe false env cmd) h evt t ↔ Fields.Passed env h cmd evt t := by
  constructor
  · intro run
    cases cmd with
    | same l r =>
      obtain ⟨x,before,left,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨y,after,right,last⟩ := Runs.bind_iff.mp rest
      rw [require] at last
      split at last
      next ok =>
        cases last
        cases (Properties.same_iff _ _).mp ok
        exact .same (expression_iff.mp left) (expression_iff.mp right)
      · cases last
    | own r target =>
      rw [observe,fetch,Runs.read_iff,choose_iff] at run
      obtain ⟨hit,found,last⟩ := run
      rw [require] at last
      split at last
      next ok => cases last; cases ok; exact .own found
      · cases last
    | property =>
      obtain ⟨_,_,check,last⟩ := Runs.bind_iff.mp run
      cases last
      exact .property (probe_iff.mp check)
  · intro ok
    cases ok with
    | @same _ v _ _ _ left right =>
      rw [observe,Runs.bind_iff]
      refine ⟨_,_,expression_iff.mpr left,Runs.bind_iff.mpr
        ⟨_,_,expression_iff.mpr right,?_⟩⟩
      rw [require,ite_eq_left ((Properties.same_iff v v).mpr rfl)]
      exact .done
    | own found =>
      rw [observe,fetch,Runs.read_iff,choose_iff]
      exact ⟨_,found,by rw [require,ite_eq_left rfl]; exact .done⟩
    | property verified =>
      exact Runs.bind_iff.mpr ⟨_,_,probe_iff.mpr verified,.done⟩

theorem observe_exact (env : Fields.Env) (cmd : Fields.Check) :
    At (observe true env cmd) h (Fields.step env h cmd) := by
  cases cmd with
  | same l r =>
    rw [observe,Fields.step]
    apply At.chain (expression_exact l)
    intro x before
    apply At.chain (expression_exact r)
    intro y after
    change At (require _ _) _ (if Properties.same x y then some (Fields.Event.same x,after) else none)
    rw [require]
    split
    · exact At.done
    · exact At.blocked
  | own r expected =>
    rw [observe,Fields.step]
    apply At.read
    apply At.choose
    intro hit
    rw [require]
    split
    · exact At.done
    · exact At.blocked
  | property p =>
    rw [observe,Fields.step]
    apply At.chain probe_exact
    intro old next
    exact At.done

end JsProof.Test262.AsyncElementsComposition
