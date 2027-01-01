import FlowAsyncGetterOps
import Test262AsyncGeneratorGetterLaunch

/-!
The own accessor runs on the promise, allocates the exception and
records the exact receiver. Inspecting the message is a second Get on
the exception. Neither operation mutates the promise table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGetterComposition
open AsyncGeneratorGetter
open PromiseMethod (World Job)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open Values (Text)
abbrev Script := AsyncGeneratorGetter.Program
abbrev StoreState := AsyncGeneratorGetter.Store

def constructor (message : Text) : Code StoreState Nat :=
  .action (abrupt message) "constructor did not throw an object"

def getMessage (message : Text) (id : Nat) : Code StoreState Text :=
  .action (fun h => inspect message h id) "no own message"

theorem accessor (message : Text) {id : Nat} {h : StoreState} :
    Runs machine (constructor message) installed id h ↔
    id = 5 ∧ h = invoked message ∧
      Objects.Get (getter message) installed 0 constructorKey (.object 0) 2
        (.throwValue (.object id),h) := by
  rw [Flow.Linear.runs_iff,constructor,Flow.Linear.action,raised]
  constructor
  · intro ok
    cases ok
    exact ⟨rfl,rfl,thrown _⟩
  · rintro ⟨rfl,rfl,_⟩
    rfl

theorem readback (message : Text) :
    Runs machine ((constructor message).bind (getMessage message))
      installed message (invoked message) := by
  rw [Runs.bind_iff]
  refine ⟨5,invoked message,(accessor _).mpr ⟨rfl,rfl,thrown _⟩,?_⟩
  rw [Flow.Linear.runs_iff,getMessage,Flow.Linear.action]
  exact message_checked _

def rejectRequest (c : Client) (msg : Text) (id : Nat) : Code Context Packet :=
  (isolate c.heap (constructor msg)).bind fun (e,h) =>
    .done ({c with heap := h,result := none},
      [.alloc,rejectWith id (.object e),.alloc,on id (id+1),.alloc,deliver (id+1) (id+2)])

theorem reject_eq (c msg id s) :
    effect (rejectRequest c msg id) s = (close c msg id).map (fun out => (out,s)) := by
  rw [rejectRequest,Flow.Linear.sequence,Flow.Linear.isolate_eq,constructor,Flow.Linear.action,close]
  rcases abrupt msg c.heap with _|⟨_,_⟩ <;> rfl

def caught (c : Client) (msg : Text) (replacement : Values.Datum) (r : Async.Outcome) :
    Code Context Packet :=
  fetch (c.answer r) fun _ =>
    (isolate c.heap (constructor msg)).bind fun (e,h) =>
      .done ({c with heap := h,caught := some e,result := none},
        [.alloc,.alloc,fulfil 7 (.scalar replacement),on 7 6,fulfil 3 (.promise 6)])

theorem caught_eq (c msg replacement r s) :
    effect (caught c msg replacement r) s =
      (recover c msg replacement r).map (fun out => (out,s)) := by
  rw [caught,recover]
  cases c.answer r with
  | none => rfl
  | some =>
    rw [Flow.Linear.lookup]
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,constructor,Flow.Linear.action]
    rcases abrupt msg c.heap with _|⟨_,_⟩ <;> rfl

def verify (c : Client) (src : Poison) (id child : Nat) (expected : Text)
    (before after : List AsyncGeneratorGetter.Test) : Code Context Packet :=
  .read fun _ =>
    if !passes before then .done (c.failure child before)
    else (isolate c.heap (getMessage src.message id)).bind fun (msg,h) =>
      .done (Client.observe {c with heap := h} child (before ++ (⟨.text msg,.text expected⟩ :: after)))

theorem verify_eq (c src id child expected before after s) :
    effect (verify c src id child expected before after) s =
      (c.checked src id child expected before after).map (fun out => (out,s)) := by
  rw [verify,effect,Client.checked]
  cases passes before with
  | false => rfl
  | true =>
    rw [Bool.not_true,ite_eq_right Bool.false_ne_true,Flow.Linear.sequence,Flow.Linear.isolate_eq,
      getMessage,Flow.Linear.action]
    rcases inspect src.message c.heap id with _|⟨_,_⟩ <;> rfl

end JsProof.Test262.AsyncGetterComposition
