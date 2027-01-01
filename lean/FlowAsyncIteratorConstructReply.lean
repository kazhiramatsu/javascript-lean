import FlowAsyncIteratorConstructPull

/-! The native result checks its promise identity before done. Reading
value is confined to the branch that will define another element. The
input path supplies the arguments to the constructor before iteration. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorConstructComposition
open AsyncIteratorConstruct hiding store settle
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def receive (a : Active) (dst k id : Nat) (out : Async.Outcome) : Action :=
  insist (decide (out = AsyncIteratorClose.result id)) <|
    fetch (Indexed.read a.heap id doneKey) fun
    | .primitive (.flag true) => finish a dst k
    | .primitive (.flag false) => fetch (Indexed.read a.heap id valueKey) (write a dst k)
    | _ => .blocked "unexpected done flag"

theorem receive_eq (s : World) (a : Active) (dst k id : Nat) (out : Async.Outcome) :
    store (receive a dst k id out) s = AsyncIteratorConstruct.receive s a dst k id out := by
  rw [receive,store_test,AsyncIteratorConstruct.receive]
  apply continue_eq; intro
  apply store_lookup; intro v
  cases v with
  | primitive d =>
    cases d with
    | flag b =>
      cases b with
      | true => exact finish_eq _ _ _ _
      | false =>
        dsimp only
        rw [ite_eq_right Bool.false_ne_true]
        apply store_lookup; intro
        exact write_eq _ _ _ _ _
    | _ => rfl
  | _ => rfl

def answer (a : Active) (src dst k : Nat) (out : Async.Outcome) : Action :=
  .read fun s => fetch (s.answer src out) fun
    | .item _ true => finish a dst k
    | .item v false => match v.value with
      | .scalar d => write a dst k (.primitive d)
      | _ => .blocked "expected scalar item"
    | _ => .blocked "unexpected adapter rejection"

theorem answer_eq (s : World) (a : Active) (src dst k : Nat) (out : Async.Outcome) :
    store (answer a src dst k out) s = AsyncIteratorConstruct.answer s a src dst k out := by
  rw [answer,store_read,AsyncIteratorConstruct.answer]
  apply store_lookup; intro ans
  cases ans with
  | reject => rfl
  | item v b =>
    cases b with
    | true => exact finish_eq _ _ _ _
    | false =>
      dsimp only
      rw [ite_eq_right Bool.false_ne_true]
      cases v.value with
      | scalar => exact write_eq _ _ _ _ _
      | _ => rfl

def launch (b : Builder) (dst : Nat) (x : AsyncIteratorConstruct.Input) : Action :=
  .read fun s => fetch (acquire b x) fun (way,h) =>
    fetch (b.build h way.size s.extra.state.calls) fun result =>
      let a : Active := ⟨b,way,result.id,result.heap,result.calls,false,false⟩
      .write (AsyncIteratorConstruct.store (disjoint s dst) a) (pull a dst 0)

theorem launch_eq (b : Builder) (s : World) (dst : Nat) (x : AsyncIteratorConstruct.Input) :
    store (launch b dst x) s = AsyncIteratorConstruct.launch b s dst x := by
  rw [launch,store_read,store_fetch,AsyncIteratorConstruct.launch,setup]
  rcases acquire b x with _|⟨way,h⟩
  · rfl
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_fetch]
  cases b.build h way.size s.extra.state.calls with
  | none => rfl
  | some => exact pull_eq _ _ _ _

end JsProof.Test262.AsyncIteratorConstructComposition
