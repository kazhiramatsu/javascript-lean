import FlowAsyncConstructLaunch
import Test262AsyncConstructRules
import FlowAsyncEdgePlan

/-!
Resume the yield before answering the queued second request. Check
the identity, value and done flag in that order. A syntax-error handler
checks the rejection's actual prototype chain in the projected realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncConstructComposition
open AsyncConstruct
open Values (Text Datum)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open AsyncGeneratorRequests (ended)

def discharge (a : Actor) (out : Async.Outcome) : Code World Batch :=
  .read fun _ =>
    match a.queue.pending with
    | [x,y] =>
      let reply := answer out
      .done ({a with queue := (a.queue.reply x reply [y]).close},
        [.settle x (reply.result x),.settle y (ended.result y)])
    | _ => .blocked "expected both requests"

theorem discharge_eq (a out w) :
    effect (discharge a out) w = (yieldValue a out).map (fun x => (x,w)) := by
  rw [discharge,effect,yieldValue]
  rcases a.queue.pending with _|⟨x,_|⟨y,_|_⟩⟩ <;> cases out <;> rfl

theorem discharge_order {a out w t ops u}
    (run : Runs machine (discharge a out) w (t,ops) u) :
    ∃ x y, a.queue.pending = [x,y] ∧ t.queue.pending = [] ∧
      t.queue.delivered = a.queue.delivered ++ [(x,answer out),(y,ended)] := by
  rw [Flow.Linear.runs_iff,discharge_eq] at run
  apply both_delivered (ops := ops)
  apply yield_iff.mp
  cases h : yieldValue a out <;> rw [h] at run <;> cases run <;> rfl

def test (c : Call) (a : Actor) (id dst : Nat) (out : Async.Outcome) : Code World Batch :=
  fetch (deliver a id out) fun
    | .item v done =>
      let want := if id = 0 then c.first.getD c.last else c.last
      let valueOK := v.same (.scalar want.value)
      let doneOK := decide (done = want.done)
      insist valueOK <| .read fun _ => insist doneOK <|
        .done ({a with checks := a.checks ++ [valueOK,doneOK]},[.settle dst Async.unitResult])
    | _ => .blocked "unexpected rejection"

theorem test_eq (c a id dst out w) :
    effect (test c a id dst out) w =
      (AsyncConstruct.compare c a id dst out).map (fun x => (x,w)) := by
  rw [test,AsyncConstruct.compare]
  rcases deliver a id out with _|⟨v,done⟩|_ <;> try rfl
  dsimp only [fetch,Bind.bind,Option.bind]
  generalize (if id = 0 then c.first.getD c.last else c.last) = want
  cases v.same (.scalar want.value) <;> cases decide (done = want.done) <;> rfl

def inspectError (a : Actor) (out : Async.Outcome) : Code World Batch :=
  fetch (deliver a 0 out) fun r =>
    .read fun _ =>
      .done (a,[.settle 1 (if accepted r then Async.unitResult else .rejected (.testError 1))])

theorem inspectError_eq (a out w) :
    effect (inspectError a out) w = (rejectCheck a out).map (fun x => (x,w)) := by
  rw [inspectError,rejectCheck]
  rcases deliver a 0 out with _|(_|_) <;> rfl

end JsProof.Test262.AsyncConstructComposition
