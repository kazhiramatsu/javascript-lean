import FlowBufferConvert
import FlowClassOrdinaryGet
import FlowLinearSample
import FlowDataViewEvents
import Test262BufferAttempt

/-!
ToNumber is an actual primitive-conversion plan over a private heap.
The reentrant valueOf hook detaches the captured buffer and records
its invocation. The receiver passed to the hook remains the argument
object, distinct from that captured buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferAttemptComposition
open Values Objects Objects.Buffers Objects.Buffers.Attempt Flow.Linear BufferAttempt
open DataViewFlow (Trace)
variable {op : Operation} {a : Argument} {b : Slots} {c : Case} {result : Report}
  {xs ys : List Case} {p : BufferAttempt.Program} {results : List Report} {strict : Bool}


abbrev Hook := Code (Heap State) (Objects.Completion Objects.Value)

def appendLog (events : List Event) (result : Objects.Value) : Hook :=
  .read fun h => .write {h with extra.log := h.extra.log ++ events} (.done (.normal result))

def valueMethod : Argument → Hook
  | .hostile => appendLog [.valueOf] (.object 3)
  | .hook false => appendLog [.valueOf,.called] .undef
  | .hook true => .read fun h =>
    fetch h.extra.buffer.detach fun detached =>
      .write {h with extra.buffer := detached} (appendLog [.valueOf,.detach,.called] .undef)
  | _ => .blocked "unexpected valueOf"

def call (a : Argument) : Objects.Value → Objects.Value → List Objects.Value → Hook
  | .object 1,.object 0,[] => valueMethod a
  | .object 2,.object 0,[] =>
    match a with
    | .hostile => appendLog [.toString] (.object 4)
    | _ => .blocked "unexpected toString"
  | _,_,_ => .blocked "unrecognized callback"

theorem call_eq (a : Argument) (fn self args) (h : Heap State) :
    effect (call a fn self args) h = invoke a h fn self args := by
  cases fn with
  | symbol | primitive => rfl
  | object fn =>
    cases fn with
    | zero => rfl
    | succ fn =>
      cases fn with
      | zero =>
        cases self with
        | symbol | primitive => rfl
        | object id =>
          cases id with
          | succ => rfl
          | zero =>
            cases args with
            | cons => rfl
            | nil =>
              cases a with
              | hook detach =>
                cases detach with
                | false => rfl
                | true =>
                  rw [call,valueMethod,effect,invoke]
                  dsimp only
                  cases h.extra.buffer.detach <;> rfl
              | _ => rfl
      | succ fn =>
        cases fn with
        | succ => rfl
        | zero =>
          cases self with
          | symbol | primitive => rfl
          | object id =>
            cases id with
            | succ => rfl
            | zero =>
              cases args with
              | cons => rfl
              | nil => cases a <;> rfl

def methods (a : Argument) : Flow.Coercion.Methods State Empty Empty where
  get i k := Flow.OrdinaryAccess.get (fun _ _ _ => .done .typeError) i k (.object i) 2
  callable := (ops a).conversion.callable
  call := call a

theorem models (a : Argument) : Flow.Coercion.Models machine (methods a) (ops a).conversion := by
  have dispatch : Flow.OrdinaryAccess.Dispatches (machine (W := Heap State))
      (fun _ _ _ => .done .typeError) (fun _ _ _ h => (.typeError,h)) :=
    fun _ _ _ => Flow.Effect.Implements.done _
  refine ⟨fun i k => Flow.OrdinaryAccess.get_iff dispatch i k (.object i) 2,fun _ _ => rfl,?_⟩
  intro fn self args h answer t
  change Flow.Runs machine (call a fn self args) h answer t ↔ invoke a h fn self args = some (answer,t)
  rw [runs_iff,call_eq]

def numeric (a : Argument) := BufferConversion.numeric (methods a) (ops a) a.value

theorem numeric_eq (a : Argument) (b : Slots) :
    effect (numeric a) (heap a b) = Attempt.convert b a :=
  BufferConversion.numeric_eq (models a) a.value (heap a b)

theorem detached (n : Nat) (m : Option Nat) :
    Trace (numeric (.hook true)) (heap (.hook true) (.array n m)) (.normal .nan)
      {heap (.hook true) (.array n m) with extra := ⟨.detached m,[.valueOf,.detach,.called]⟩} := by
  rw [Trace,trace_iff,numeric_eq,Attempt.reentered]

end JsProof.Test262.BufferAttemptComposition
