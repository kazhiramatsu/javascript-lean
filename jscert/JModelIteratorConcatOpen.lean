import JModelIteratorConcatCapture
import FlowTypedSequenceIteration

/-!
When a pending input is reached, the VM dispatches its saved method on the original receiver. Only a returned object permits a lookup of next. An iterator step then uses that saved next value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatPlan
open Test262 Objects
open Assignment.Closing (Hooks)
open Iteration (Record Move)
open Iteration.Concat (Input)
open Iteration.Helper (Cell Memory Segment Answer Request phase finish finishClose completed Yielded)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq)
variable {S : Type}

def request (ops : Hooks S) (i : Input) : Code (Heap S) (Objects.Completion ObjectId) :=
  .read fun h =>
    if ops.callable h i.method then
      (KeyedConstruction.dispatch ops i.method (.object i.receiver) []).bind fun
        | .normal (.object id) => .done (.normal id)
        | .normal _ => .done .typeError
        | .typeError => .done .typeError
        | .throwValue e => .done (.throwValue e)
    else .done .typeError

theorem request_eq (ops : Hooks S) (i : Input) (h : Heap S) :
    effect (request ops i) h =
      some (Iteration.openMethod ops i.receiver (.normal (.object i.method),h)) := by
  rw [request,effect]
  rw [Iteration.openMethod,Keyed.Constructor.call] <;> try (intro h; cases h)
  cases ops.callable h i.method with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [sequence,KeyedConstruction.dispatch,effect]
    cases ops.call i.method (.object i.receiver) [] h with
    | mk r t => cases r with
      | normal v => cases v <;> rfl
      | _ => rfl

def obtainRecord (ops : Hooks S) (i : Input) : Code (Heap S) (Objects.Completion Record) :=
  (request ops i).bind fun
    | .normal it => Flow.TypedSequence.capture ops it
    | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)

theorem obtain_eq (ops : Hooks S) (i : Input) (h : Heap S) :
    effect (obtainRecord ops i) h =
      Iteration.openDirect ops i.receiver (.normal (.object i.method),h) := by
  rw [obtainRecord,sequence,request_eq,Iteration.openDirect]
  cases Iteration.openMethod ops i.receiver (.normal (.object i.method),h) with
  | mk r t => cases r with
    | normal it => exact Flow.TypedSequence.capture_effect ops it t
    | _ => rfl

def first (ops : Hooks (Cell S)) (i : Input) :
    Code (Memory S) (Objects.Completion (Option Yielded)) :=
  (obtainRecord ops i).bind fun
    | .normal r => (Flow.TypedSequence.advance ops r).bind fun m =>
      .read fun t => .done (Iteration.Concat.project r (m,t)).1
    | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)

theorem first_eq (ops : Hooks (Cell S)) (i : Input) (h : Memory S) :
    effect (first ops i) h = Iteration.Concat.first ops h i := by
  rw [first,sequence,obtain_eq,Iteration.Concat.first]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | typeError | throwValue => rfl
  | normal r =>
    dsimp only
    rw [sequence,Flow.TypedSequence.advance_effect]
    apply continue_eq
    rintro ⟨move,u⟩
    cases move with
    | failed atOp why => cases why <;> rfl
    | _ => rfl

theorem first_iff {ops : Hooks (Cell S)} {i : Input}
    {h t : Memory S} {r : Objects.Completion (Option Yielded)} :
    Ends (first ops i) h r t ↔ Iteration.Concat.First ops h i (r,t) := by
  rw [relation,Flow.Linear.runs_iff,first_eq,Iteration.Concat.first_iff]

end JsProof.JSCert.Registered.ConcatPlan
