import JModelIteratorSuspendClose

/-!
A helper return stores a fresh iterator result only on normal completion. A yielded value leaves its optional inner record live. A thrown completion closes the frame without allocating.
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

abbrev Result := Objects.Completion Objects.Value
abbrev Reply := Objects.Completion (Option Yielded)
abbrev Task (S : Type) := Code (Memory S) Reply

def output (proto : ObjectId) (v : Objects.Value) (done : Bool) : Code (Memory S) Result :=
  .read fun h =>
    let (i,t) := h.allocate (IteratorResult.object proto v done)
    .write t (.done (.normal (.object i)))

def settle (p : ObjectId) : Reply → Code (Memory S) Result
  | .normal (some y) => .read fun h =>
    .write (phase h (.suspendedYield y.inner)) (output p y.value false)
  | .normal none => .read fun h =>
    .write (phase h .completed) (output p .undef true)
  | .typeError => .read fun h => .write (phase h .completed) (.done .typeError)
  | .throwValue e => .read fun h => .write (phase h .completed) (.done (.throwValue e))

theorem settled (p : ObjectId) (y : Reply) (h : Memory S) :
    effect (settle p y) h = some (finish p (y,h)) := by
  cases y with
  | normal y => cases y <;> rfl
  | _ => rfl

def leave (p : ObjectId) (task : Code (Memory S) (Objects.Completion Unit)) : Code (Memory S) Result :=
  task.bind fun y => settle p (y.map fun _ => none)

theorem leave_eq (p : ObjectId) (task : Code (Memory S) (Objects.Completion Unit)) (h : Memory S) :
    effect (leave p task) h = (effect task h).map (finishClose p) := by
  rw [leave,sequence]
  cases effect task h with
  | none => rfl
  | some res =>
    obtain ⟨r,t⟩ := res
    exact settled _ _ _

theorem next_eq (p : ObjectId) (job : Task S) (h : Memory S) :
    effect (job.bind (settle p)) h = (effect job h).map (finish p) := by
  rw [sequence]
  cases effect job h with
  | none => rfl
  | some res =>
    obtain ⟨r,t⟩ := res
    exact settled _ _ _

end JsProof.JSCert.Registered.IteratorSuspend
