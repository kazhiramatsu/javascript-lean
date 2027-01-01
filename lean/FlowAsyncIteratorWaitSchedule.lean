import FlowAsyncIteratorWaitHold

/-! A zero await consumes a job. The timer never settles the public
promise directly and only the earlier then-handler can set notified. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorWaitComposition
open AsyncIteratorWait
open AsyncIteratorClose (World Event Attempt)
open AsyncIteratorCloseComposition (Action ready launch react)
open AsyncIteratorReject.Assertion (Case)
open AsyncIteratorReject.Assertion (Constructor unit)
open Flow.Linear (store store_bind store_fetch store_then store_require
  store_read store_write store_test fetch require insist)
open FromSyncComposition (allocate on attach settle)

def pause (n : Nat) : Action := ready zero main (.tick n)

def step (p : AsyncIteratorWait.Program) (src dst : Nat) (k : Event)
    (r : Async.Outcome) : Action :=
  match k with
  | .tick n =>
    require (dst = main ∧ r = zero) <| match n with
    | 0 => release p
    | i+1 => pause i
  | .mark =>
    require (src = subject) <| .read fun s =>
      .write (AsyncIteratorClose.replace s {s.extra.state with notified := true}) (settle dst unit)
  | other => react src dst other r

theorem step_eq (p : AsyncIteratorWait.Program) (s : World) (src dst : Nat)
    (k : Event) (r : Async.Outcome) : store (step p src dst k r) s =
      handle p.expected s src dst k r := by
  cases k with
  | tick n =>
    dsimp only [step,handle]
    rw [store_require]
    cases (guard (dst = main ∧ r = zero) : Option Unit) with
    | none => rfl
    | some =>
      cases n with
      | zero => exact release_eq p _
      | succ => exact AsyncIteratorCloseComposition.ready_eq _ _ _ _
  | mark =>
    rw [step,store_require,store_read,store_write,FromSyncComposition.settle_eq]; rfl
  | _ => dsimp only [step,handle]; rw [AsyncIteratorCloseComposition.react_eq]

def observe : Action :=
  .read fun s => insist s.extra.state.notified AsyncIteratorCloseComposition.observe

theorem observe_eq (s : World) : store observe s = after s := by
  rw [observe,store_read,store_test,AsyncIteratorCloseComposition.observe_eq]
  rfl

def ops (p : AsyncIteratorWait.Program) : FromAssertionComposition.Ops p.model :=
  ⟨launch,step p,observe,AsyncIteratorCloseComposition.launch_eq,step_eq p,observe_eq⟩

def schedule (id : Nat) : Nat → Action
  | 0 => .blocked "expected at least one delay"
  | n+1 => (pause n).bind fun _ => attach id .report

def start (p : AsyncIteratorWait.Program) : Action :=
  allocate.bind fun mainId => allocate.bind fun subjectId =>
    (launch subjectId p.attempt).bind fun _ =>
      (attach subjectId (.step .mark)).bind fun _ => schedule mainId p.count

def initial : World := {extra := {state := {}}}

theorem start_eq (p : AsyncIteratorWait.Program) : store (start p) initial = p.start := by
  rw [start,store_bind,FromSyncComposition.allocate_eq,Program.start]
  dsimp only [Option.bind_eq_bind,Option.bind,AsyncIteratorReject.Assertion.allocate]
  rw [store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,initial]
  rw [store_then,AsyncIteratorCloseComposition.launch_eq]
  generalize AsyncIteratorClose.launch _ _ _ = result
  cases result with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_then,FromAssertionComposition.attach_eq]
    generalize AsyncIteratorReject.Assertion.attach _ _ _ = observed
    cases observed with
    | none => rfl
    | some u =>
      cases p.count with
      | zero => rfl
      | succ n =>
        dsimp only [Option.bind_eq_bind,Option.bind,schedule,pause,tick]
        rw [store_then,AsyncIteratorCloseComposition.ready_eq]
        cases AsyncIteratorClose.ready u zero main (.tick n) with
        | none => rfl
        | some => exact FromAssertionComposition.attach_eq _ _ _

end JsProof.Test262.AsyncIteratorWaitComposition
