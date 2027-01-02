import JModelIteratorSuspendResult

/-!
The VM receives an arbitrary implementation of the helper body. Only a next request in a suspended state invokes it. The closing path distinguishes an unstarted helper from a saved inner continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorSuspend
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open Iteration.Helper (Machine Cell Memory Segment Phase Request phase Yielded finish finishClose)
open IteratorReturn (close close_eq)
variable {S : Type} {ops : Hooks (Cell S)} {h u : Memory S}
  {inner : Option Record} {outer : ObjectId} {q : Request} {m : Machine S}

abbrev Body (S : Type) := Option Record → Task S

def Models (m : Machine S) (body : Body S) : Prop :=
  ∀ inner h, effect (body inner) h = m.work inner h

def resume (m : Machine S) (body : Body S) (q : Request) : Code (Memory S) Result :=
  .read fun h =>
    match h.extra.phase,q with
    | .executing,_ => .done .typeError
    | .completed,_ => output m.prototype .undef true
    | .suspendedStart,.leave =>
      .write (phase h .completed)
        (leave m.prototype (close m.hooks m.outer.iterator (.normal ())))
    | .suspendedYield inner,.leave =>
      .write (phase h .executing)
        (leave m.prototype (pair m.hooks m.outer.iterator inner))
    | .suspendedStart,.next =>
      .write (phase h .executing) ((body none).bind (settle m.prototype))
    | .suspendedYield inner,.next =>
      .write (phase h .executing) ((body inner).bind (settle m.prototype))

variable {body : Body S}

theorem resume_eq (ok : Models m body) (q : Request) (h : Memory S) :
    effect (resume m body q) h = Iteration.Helper.resume m h q := by
  rw [resume,effect,Iteration.Helper.resume.eq_def]
  cases h.extra.phase with
  | suspendedStart =>
    cases q with
    | leave => dsimp only; rw [effect,leave_eq,close_eq]
    | next => dsimp only; rw [effect,next_eq,ok]
  | suspendedYield inner =>
    cases q with
    | leave => dsimp only; rw [effect,leave_eq,pair_eq]
    | next => dsimp only; rw [effect,next_eq,ok]
  | _ => rfl

theorem resume_iff (ok : Models m body) {result : Result} :
    Ends (resume m body q) h result u ↔ Iteration.Helper.Resumed m h q (result,u) := by
  rw [relation,Flow.Linear.runs_iff,resume_eq ok,Iteration.Helper.resume_iff]

theorem busy (executing : h.extra.phase = .executing) :
    Ends (resume m body q) h .typeError h := by
  rw [relation,Flow.Linear.runs_iff,resume,effect,executing]
  rfl

theorem done (closed : h.extra.phase = .completed) :
    Ends (resume m body q) h (Iteration.Helper.completed m.prototype h).1
      (Iteration.Helper.completed m.prototype h).2 := by
  rw [relation,Flow.Linear.runs_iff,resume,effect,closed]
  rfl

end JsProof.JSCert.Registered.IteratorSuspend
