import FlowAsyncReentryClient

/-!
Returning checks the readiness marker in addition to the result
fields. Throwing captures the actual reason for the final observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReentryComposition
open AsyncReentry
open AsyncGeneratorQueue (Step Continuation Response beginRequest)
open Values (Datum Text)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def validate (a : Actor) (v : Async.Value) (done : Bool) (test : Fields) (dst : Nat) : Emit :=
  let b := resultFields a v done test
  insist (b.checks.all id) (.done (b,[success dst]))

def innerResult (p : Client) (a : Actor) (out : Async.Outcome) (dst : Nat) : Emit :=
  match p with
  | .nested _ inner .. =>
    (receive a 1 out).bind fun r =>
      match inner,r with
      | .returning _ test,.item v done =>
        validate {a with checks := a.checks ++ [a.ready]} v done test dst
      | .returning ..,.reject _ => .blocked "return unexpectedly rejected"
      | .throwing _,.reject e => .done ({a with caught := some e,order := a.order+1},[success dst])
      | .throwing _,.item .. => .done ({a with reports := a.reports ++ [.testError dst]},[success dst])
  | _ => .blocked "no interrupt"

theorem innerResult_eq (p a out dst w) : effect (innerResult p a out dst) w =
    (middle p a out dst).map (fun x => (x,w)) := by
  cases p with
  | one | message => rfl
  | nested _ inner _ _ _ =>
    rw [innerResult,Flow.Linear.sequence,receive_eq,middle]
    dsimp only
    rcases delivered _ _ _ with _|⟨v,d⟩|⟨e⟩
    · rfl
    · cases inner with
      | throwing => rfl
      | returning _ test =>
        dsimp only [validate,bind,Option.bind,Option.map]
        cases (resultFields {a with checks := a.checks ++ [a.ready]} v d test).checks.all id <;> rfl
    · cases inner <;> rfl

def finalResult (p : Client) (a : Actor) (out : Async.Outcome) (request dst : Nat) : Emit :=
  match p with
  | .nested _ _ _ _ test =>
    (receive a request out).bind fun r =>
      match r with
      | .item v d => validate a v d test dst
      | .reject _ => .blocked "unexpected last rejection"
  | _ => .blocked "no final request"

theorem finalResult_eq (p a out request dst w) :
    effect (finalResult p a out request dst) w =
      (last p a out request dst).map (fun x => (x,w)) := by
  cases p with
  | one | message => rfl
  | nested _ _ _ _ test =>
    rw [finalResult,Flow.Linear.sequence,receive_eq,last]
    dsimp only
    rcases delivered _ _ _ with _|⟨v,d⟩|⟨e⟩
    · rfl
    · dsimp only [validate,bind,Option.bind,Option.map]
      cases (resultFields a v d test).checks.all id <;> rfl
    · rfl

end JsProof.Test262.AsyncReentryComposition
