import Test262AsyncGeneratorQueueIssue

/-!
An assertion failure throws a Test262Error. A missing rejection handler forwards the exception. An unexpected fulfillment at then($DONE, onRejected) reports the iterator-result object. On success the nested request is submitted before the current callback returns undefined. A non-final catch propagates that undefined or reports the rejection. The last link has two $DONE handlers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
open Async (Outcome)

def Expectation.agrees : Expectation → Response → Bool
  | .item v done,.item actual flag => actual.same (.scalar v) && decide (flag = done)
  | .rejection expected,.reject e => e.same (if expected then .promise 0 else .object 0)
  | _,_ => false

theorem Expectation.agrees_iff (want : Expectation) (got : Response) :
    want.agrees got = true ↔ got = want.response := by
  cases want with
  | item v done =>
    cases got with
    | item actual flag =>
      rw [agrees,Bool.and_eq_true,Async.Value.same_iff,decide_eq_true_eq,response,Response.item.injEq]
    | reject => constructor <;> intro h <;> cases h
  | rejection expected =>
    cases got with
    | reject e =>
      cases expected <;> rw [agrees,Async.Value.same_iff,response,Response.reject.injEq] <;> rfl
    | item => cases expected <;> constructor <;> intro h <;> cases h

def failed (id : Nat) (s : Trace) : Expectation → Response → Trace × Outcome
  | .item ..,.reject e => (s,.rejected e)
  | .rejection _,.item .. => (s.report (.object (2*id+2)),Async.unitResult)
  | _,_ => (s,.rejected (.testError (2*id+2)))

def react (fresh id child : Nat) (s : Trace) (cursor : Cursor)
    (l : Link) (rest : List Link) (r : Response) : Batch :=
  let seen := s.observe r
  if l.expected.agrees r then
    let next := submit fresh cursor seen rest
    (next.1,next.2 ++ [.settle child Async.unitResult])
  else
    let bad := failed id seen l.expected r
    (⟨.idle cursor,{ bad.1 with checks := false }⟩,[.settle child bad.2])

def deliver (fresh id : Nat) (s : Trace) (l : Link) (rest : List Link)
    (k : Continuation) (r : Outcome) : Batch :=
  let t := resume id k r
  (t.submit id s.resumed l rest,t.command.ops fresh id)

def terminal (s : Actor) (child : Nat) (last : Bool) (r : Outcome) : Batch :=
  let t := { s.log with pending := s.log.pending - 1 }
  let next := match r with
    | .fulfilled v => if last then t.report v else t
    | .rejected e => t.report e
  let outgoing := match last,r with
    | false,.fulfilled v => Outcome.fulfilled v
    | _,_ => Async.unitResult
  (⟨s.port,next⟩,[.settle child outgoing])

def advance (fresh : Nat) (s : Actor) : Job → Option Batch
  | (.resume id,r) => do
    let .active request l rest (.pause _ k) := s.port | none
    guard (request = id)
    return deliver fresh id s.log l rest k r
  | (.client id child,r) => do
    let .active request l rest (.answer cursor response) := s.port | none
    guard (request = id)
    guard (r = response.result id)
    return react fresh id child s.log cursor l rest response
  | (.finish child last,r) => do
    guard (s.log.pending > 0)
    return terminal s child last r

end JsProof.Test262.AsyncGeneratorQueue
