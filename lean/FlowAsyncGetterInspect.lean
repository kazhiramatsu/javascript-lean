import FlowAsyncGetterRead
import Test262AsyncGeneratorGetterEngine

/-!
An early mismatch rejects its listener without invoking the getter.
Successful inspection of the first result enables the return request.
A caught error is checked only after the replacement result arrives.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGetterComposition
open AsyncGeneratorGetter
open PromiseMethod (World Job)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def checkFirst (c : Client) (first : Expected) (message : Values.Text) (r : Async.Outcome) :
    Code Context Packet :=
  fetch (c.answer r) fun out =>
    let ts := out.tests first
    if !passes ts then .done (c.failure 3 ts)
    else (rejectRequest (c.record ts) message 4).bind fun (next,ops) =>
      .done (next,assertions ts ++ ops ++ [fulfil 3 Async.undef])

theorem first_eq (c first msg r s) :
    effect (checkFirst c first msg r) s = (barrier c first msg r).map (fun out => (out,s)) := by
  rw [checkFirst,barrier]
  cases c.answer r with
  | none => rfl
  | some out =>
    dsimp only [fetch,Bind.bind,Option.bind]
    cases passes (out.tests first) with
    | false => rfl
    | true =>
      rw [Bool.not_true,ite_eq_right Bool.false_ne_true,Flow.Linear.sequence,reject_eq]
      rcases close (c.record (out.tests first)) msg 4 with _|⟨_,_⟩ <;> rfl

theorem prevented {c : Client} {r out first}
    (answer : c.answer r = some out) (bad : passes (out.tests first) = false)
    (msg : Values.Text) (s : Context) :
    Runs machine (checkFirst c first msg r) s (c.failure 3 (out.tests first)) s := by
  rw [Flow.Linear.runs_iff,first_eq,barrier,answer]
  dsimp only [Bind.bind,Option.bind]
  rw [bad]
  rfl

def inspectReject (p : Script) (c : Client) (child : Nat) (marked : Bool) :
    Async.Outcome → Code Context Packet
  | .rejected (.object id) =>
    let before := if marked then [AsyncGeneratorGetter.Test.mk (.flag c.marked) (.flag true)] else []
    verify c p.source id child p.message before []
  | .fulfilled _ => .done (c,[rejectWith child (.testError child)])
  | _ => .blocked "no exception object"

theorem rejectCheck_eq (p c child marked r s) :
    effect (inspectReject p c child marked r) s =
      (checkReject p c child marked r).map (fun out => (out,s)) := by
  cases r with
  | fulfilled => rfl
  | rejected v =>
    cases v with
    | object => exact verify_eq _ _ _ _ _ _ _ _
    | _ => rfl

def inspectCatch (p : Script) (c : Client) (expected : Expected) (r : Async.Outcome) :
    Code Context Packet :=
  fetch c.caught fun id =>
    fetch (c.answer r) fun out => verify c p.source id 4 p.message [] (out.tests expected)

theorem catch_eq (p c expected r s) :
    effect (inspectCatch p c expected r) s =
      (checkCatch p c expected r).map (fun out => (out,s)) := by
  rw [inspectCatch,checkCatch]
  cases c.caught with
  | none => rfl
  | some id =>
    cases c.answer r with
    | none => rfl
    | some => exact verify_eq _ _ _ _ _ _ _ _

end JsProof.Test262.AsyncGetterComposition
