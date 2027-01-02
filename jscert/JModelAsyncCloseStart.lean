import JModelAsyncBatch
import Test262AsyncCloseFrame

/-!
Start with the first iterator result, then subscribe body, inspection
and report in order. The body job uses the heap left by next. The
close method can terminate immediately or save the previous exit and
suspend before any comparison can occur.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CloseClient
open Test262 Flow.Linear AsyncMachine
open AsyncClose (World Job firstNext afterNext)

def slots : Cell World (Async.State Job) where
  get s := s.tasks
  put s tasks := {s with tasks}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def subscriptions : List (AsyncEdge.Op Job) :=
  [.alloc,.alloc,.settle 1 (.fulfilled (.object 4)),.on 1 .body,
    .alloc,.on 0 .inspect,.alloc,.on 2 .report]

def start (p : AsyncClose.Program) : Code World Unit :=
  fetch (firstNext p) fun h =>
    AsyncBatch.install slots AsyncEdge.Op.apply {h} subscriptions

theorem launch (p : AsyncClose.Program) (seed : World) :
    effect (start p) seed = (AsyncClose.launch p).map (Prod.mk ()) := by
  rw [start,Flow.Linear.lookup,AsyncClose.launch]
  cases firstNext p <;> rfl

def body (p : AsyncClose.Program) : Code World Unit :=
  .read fun s =>
  fetch (afterNext p s.h) fun pending =>
  .write {s with h:=pending.2} <|
  match pending.1 with
  | .done exit => AsyncMachine.modify fun t => t.finish exit
  | .awaitResult prior v => AsyncMachine.modify fun t => t.suspend p prior v

theorem modify_effect {S : Type} (f : S → Option S) (s : S) :
    effect (AsyncMachine.modify f) s = (f s).map (Prod.mk ()) := by
  rw [AsyncMachine.modify,effect,Flow.Linear.lookup]
  cases f s <;> rfl

theorem body_effect (p : AsyncClose.Program) (s : World) :
    effect (body p) s = (AsyncClose.runBody p s).map (Prod.mk ()) := by
  rw [body,effect,Flow.Linear.lookup,AsyncClose.runBody]
  cases afterNext p s.h with
  | none => rfl
  | some pair =>
    obtain ⟨pending,h⟩ := pair
    cases pending <;> simp only [Option.bind_eq_bind,Option.bind_some,effect,modify_effect]

def react (p : AsyncClose.Program) (job : Async.Job Job) : Code World Unit :=
  match job with
  | (.body,.fulfilled (.object 4)) => body p
  | (.resume prior,outcome) =>
    fetch (AsyncClose.decode outcome) fun value =>
      AsyncMachine.modify fun s => s.finish (AsyncClose.prefer prior value)
  | (.inspect,outcome) => AsyncMachine.modify fun s => AsyncClose.inspect p s outcome
  | (.report,.fulfilled v) | (.report,.rejected v) =>
    .read fun s =>
    .write (s.report v) (AsyncMachine.modify fun t => t.settle 3 Async.unitResult)
  | _ => .blocked "unexpected result from next"

theorem reacted (p : AsyncClose.Program) (job : Async.Job Job) (s : World) :
    effect (react p job) s = (AsyncClose.handle p s job).map (Prod.mk ()) := by
  obtain ⟨task,arg⟩ := job
  cases task with
  | body =>
    cases arg with
    | rejected => rfl
    | fulfilled val =>
      cases val with
      | object id =>
        match id with
        | 0 | 1 | 2 | 3 | _ + 5 => rfl
        | 4 => exact body_effect p s
      | _ => rfl
  | resume prior =>
    change effect (fetch (AsyncClose.decode arg) fun value =>
      AsyncMachine.modify fun a : World => a.finish (AsyncClose.prefer prior value)) s =
      (AsyncClose.decode arg >>= fun value => s.finish (AsyncClose.prefer prior value)).map
        (Prod.mk ())
    cases AsyncClose.decode arg with
    | none => rfl
    | some v => exact modify_effect (fun a : World => a.finish (AsyncClose.prefer prior v)) s
  | inspect => exact modify_effect _ _
  | report =>
    cases arg with
    | fulfilled v | rejected v =>
      exact modify_effect (fun a : World => a.settle 3 Async.unitResult) (s.report v)

def processor (p : AsyncClose.Program) : LinearJobs.Processor World (Async.Job Job) :=
  AsyncBatch.processor (AsyncClose.engine p) (react p) (reacted p)

end JsProof.JSCert.Registered.CloseClient
