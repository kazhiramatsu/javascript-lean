import FlowAsyncFromSetup
import Test262AsyncIteratorCopyJobs

/-! The indexed and iterable array collectors have the same delivery
protocol. Client-specific writes include the next read. A terminal
iterator result skips writing, whereas indexed elements always write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromArrayComposition
open AsyncIteratorCopy (Handler Item delivered success request plan)
open AsyncFromSync (Machine)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
variable {S : Type}

abbrev Plan (S : Type) := FromSyncComposition.Command Handler S
abbrev State (S : Type) := Machine Handler S

structure Reader (S : Type) where
  finish : State S → Nat → Option (State S)
  write : State S → Nat → Datum → Option (State S)
  matchesResult : State S → Bool
  mark : State S → State S
  report : State S → State S

structure Ops (r : Reader S) where
  finish : Nat → Plan S
  write : Nat → Datum → Plan S
  finish_eq : ∀ s i, store (finish i) s = r.finish s i
  write_eq : ∀ s i d, store (write i d) s = r.write s i d

variable {r : Reader S} (ops : Ops r)

def client (r : Reader S) : AsyncFromSync.Client Handler S :=
  fun s src dst action outcome => do
    match action with
    | .next k =>
      guard (dst = 0)
      let .item x done ← s.answer src outcome | none
      if done then r.finish s k
      else
        let .scalar d := x.value | none
        r.write s k d
    | .element k =>
      guard (dst = 0)
      let .fulfilled (.scalar d) := outcome | none
      r.write s k d
    | .compare =>
      guard (src = 0 ∧ dst = 1 ∧ outcome = delivered)
      guard (r.matchesResult s)
      (r.mark s).settle dst success
    | .notify =>
      guard (src = 1 ∧ outcome = success)
      (r.report s).settle dst success

def dispatch (src dst : Nat) (action : Handler) (outcome : Async.Outcome) : Plan S :=
  match action with
  | .next k =>
    require (dst = 0) <| .read fun s =>
      fetch (s.answer src outcome) fun
      | .item _ true => ops.finish k
      | .item x false => match x.value with
        | .scalar d => ops.write k d
        | _ => .blocked "non-scalar element"
      | _ => .blocked "rejected copy"
  | .element k =>
    require (dst = 0) <| match outcome with
    | .fulfilled (.scalar d) => ops.write k d
    | _ => .blocked "invalid indexed value"
  | .compare =>
    require (src = 0 ∧ dst = 1 ∧ outcome = delivered) <|
      .read fun s => insist (r.matchesResult s) <| .write (r.mark s) (settle dst success)
  | .notify =>
    require (src = 1 ∧ outcome = success) <|
      .read fun s => .write (r.report s) (settle dst success)

theorem handles : FromSyncComposition.Handles (dispatch ops) (client r) := by
  intro s src dst k out
  cases k with
  | next i =>
    dsimp only [dispatch,client]
    rw [store_require,store_read]
    apply continue_eq; intro
    apply store_lookup; intro answer
    cases answer with
    | reject => rfl
    | item x done =>
      cases done with
      | true => exact ops.finish_eq _ _
      | false =>
        dsimp only
        rw [ite_eq_right Bool.false_ne_true]
        cases x.value with
        | scalar => exact ops.write_eq _ _ _
        | _ => rfl
  | element =>
    dsimp only [dispatch,client]
    rw [store_require]
    apply continue_eq; intro
    cases out with
    | rejected => rfl
    | fulfilled x =>
      cases x with
      | scalar => exact ops.write_eq _ _ _
      | _ => rfl
  | compare =>
    dsimp only [dispatch,client]
    rw [store_require,store_read,store_test,store_write,FromSyncComposition.settle_eq]
  | notify =>
    dsimp only [dispatch,client]
    rw [store_require,store_read,store_write,FromSyncComposition.settle_eq]

end JsProof.Test262.FromArrayComposition
