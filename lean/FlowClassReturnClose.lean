import FlowClassReturnOps
import Test262ClassReturnControl

/-! IteratorClose checks the captured arrow by identity and keeps effects
    from calling it, even when the pending completion is a throw. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def close (d : Definition) (source : String) (holder : ObjectId) (code : Close) : Status :=
  (record .close).bind fun _ =>
  match code with
  | .raise name =>
    fetch (fun s => s.variable name) fun
      | .error value => (record .throwError).bind fun _ => .done (.raised (.iterator value))
      | _ => .blocked "expected iterator exception value"
  | .invoke property =>
    fetch State.arrow fun
      | (.property captured key,id) =>
        if source == captured && property == key then
          fetch (fun s => s.env.h.node holder) fun obj =>
          match obj.own (arrowKey property) with
          | some (.data (.object actual) ..) =>
            if id == actual then superCall d else .blocked "different arrow"
          | _ => .blocked "missing own method"
        else .blocked "capture mismatch"
      | _ => .blocked "arrow not stored on the iterator"

theorem close_iff (d source holder code) :
    Implements machine (close d source holder code)
      (fun s => Derived.close d s source holder code) := by
  intro s out t
  dsimp only [close,Derived.close]
  rw [record,update_bind]
  cases code with
  | raise name =>
    dsimp only
    rw [fetch,Runs.read_iff]
    cases (s.note .close).variable name with
    | none => exact Implements.blocked _
    | some c =>
      cases c with
      | error => dsimp only; rw [record,update_bind]; exact Implements.done _
      | _ => exact Implements.blocked _
  | invoke property =>
    dsimp only
    rw [fetch,Runs.read_iff]
    rcases (s.note .close).arrow with _|⟨location,id⟩
    · exact Implements.blocked _
    cases location with
    | «variable» => exact Implements.blocked _
    | property captured key =>
      dsimp only [guard]
      split
      · dsimp only [Bind.bind,Option.bind]
        rw [fetch,Runs.read_iff]
        cases (s.note .close).env.h.node holder with
        | none => exact Implements.blocked _
        | some obj =>
          dsimp only [Pure.pure]
          cases obj.own (arrowKey property) with
          | none => exact Implements.blocked _
          | some desc =>
            cases desc with
            | accessor => exact Implements.blocked _
            | data v _ _ _ =>
              cases v with
              | object actual =>
                dsimp only
                split
                · exact superCall_iff _
                · exact Implements.blocked _
              | _ => exact Implements.blocked _
      · exact Implements.blocked _

def settle (prior last : Derived.Exit) : Status :=
  match prior,last with
  | .raised _,_ => .done prior
  | _,.raised _ => .done last
  | _,_ => .done prior

def finishClose (d : Definition) (source : String) (holder : ObjectId) (code : Close)
    (prior : Derived.Exit) : Status :=
  (close d source holder code).bind (settle prior)

theorem finishClose_iff (d source holder code prior) :
    Implements machine (finishClose d source holder code prior) (fun s => do
      let result ← Derived.close d s source holder code
      return combineClose prior result) := by
  apply bound (g := fun last => some (combineClose prior last)) (close_iff d source holder code)
  intro last
  cases prior <;> cases last <;> exact Implements.done _

def forOf (d : Definition) (source : String) (term : Term) : Status :=
  fetch (fun s => s.variable source) fun
    | .iterator id code =>
      (record .iterator).bind fun _ =>
      (record .next).bind fun _ =>
      (evalReturn term).bind (finishClose d source id code)
    | _ => .blocked "unavailable iterator"

theorem forOf_iff (d source term) :
    Implements machine (forOf d source term) (fun s => Derived.forOf d s source term) := by
  intro s out t
  dsimp only [forOf,Derived.forOf]
  rw [fetch,Runs.read_iff]
  cases s.variable source with
  | none => exact Implements.blocked _
  | some c =>
    cases c with
    | iterator id code =>
      dsimp only
      rw [record,update_bind,record,update_bind]
      exact bound (g := fun prior => do
        let result ← Derived.close d prior.2 source id code
        return combineClose prior.1 result) (evalReturn_iff term)
        (finishClose_iff d source id code)
    | _ => exact Implements.blocked _

theorem keep_throw {d source id code s last t} (why : Why)
    (called : Runs machine (close d source id code) s last t) :
    Runs machine (finishClose d source id code (.raised why)) s (.raised why) t :=
  Runs.bind_iff.mpr ⟨_,_,called,.done⟩

theorem replace_return {d source id code s why t} (v : JSVal)
    (called : Runs machine (close d source id code) s (.raised why) t) :
    Runs machine (finishClose d source id code (.returned v)) s (.raised why) t :=
  Runs.bind_iff.mpr ⟨_,_,called,.done⟩

end JsProof.Test262.Classes.ReturnFlow
