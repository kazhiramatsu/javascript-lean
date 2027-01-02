import Test262SymbolIdentity
import FlowTypedTransferObserve
import FlowTypedPrimitive
import Test262TypedArrayWriteSet

/-! Shared ToNumber path for set's offset and array-like length.
Inherited valueOf, an own toString, or a throwing getter each run
through the same dispatcher against the current heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransferPlans
open Flow.Linear (Code expansion machine effect isolate)
open Flow.TypedTransfer (Port Models drive bounded_iff)
open Objects (Heap)
open Objects.TypedArrays
open Objects.TypedArrays.Transfer (End Context Frame Ops)
open TypedSequencePlans (Eventually together eventual_iff)
open DataViewFlow (Trace)
variable {S A B : Type} {port : Port S} {ops : Ops S} {ctx : Context}
  {h : Heap S} {z : End S} {frame : Frame} {n : Nat} {result : A}
open Values (Datum Number)
open Objects (Calls Outcome)
open TypedPrimitive (V)
open Flow.Linear (fetch sequence effect_of_implements continue_eq lookup_eq)
open TypedPrimitiveComposition (after after_effect)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open Objects.Conversion (Operations)
variable {fire : Dispatcher S Empty Empty} {call : Calls S} {test : V → Bool}

def coercion (call : Calls S) (test : V → Bool) : Operations S where
  get h i k := Objects.get call h i k (.object i) h.nodes.length
  callable _ := test
  call h v self args := do
    let .object i := v | none
    return call i self args h

def methods (fire : Dispatcher S Empty Empty) (test : V → Bool) :
    Flow.Coercion.Methods S Empty Empty where
  get i k := .read fun h => Flow.OrdinaryAccess.get fire i k (.object i) h.nodes.length
  callable _ := test
  call v self args := match v with
    | .object i => fire i self args
    | _ => .blocked "non-object method"

theorem methods_ok (ok : Dispatches machine fire call) (test : V → Bool) :
    Flow.Coercion.Models machine (methods fire test) (coercion call test) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i k h out t
    exact Flow.Runs.read_iff.trans (Flow.OrdinaryAccess.get_iff ok i k (.object i)
      h.nodes.length)
  · intro v self args
    cases v with
    | object i => exact ok i self args
    | _ => exact Flow.Effect.Implements.blocked _

def symbol := Symbols.Constant.toPrimitive.id

def raw (fire : Dispatcher S Empty Empty) (test : V → Bool) (v : V) :
    Code (Heap S) (Objects.Completion Datum) :=
  (Flow.Coercion.run (methods fire test) symbol (some .number) v).bind fun
    | .normal (.primitive x) => .done (.normal x)
    | .normal (.symbol _) | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)
    | .normal (.object _) => .blocked "unconverted object"

theorem raw_effect (ok : Dispatches machine fire call) (test : V → Bool) (v : V) (h : Heap S) :
    effect (raw fire test v) h = TypedPrimitive.raw (coercion call test) symbol h v := by
  rw [raw,sequence,effect_of_implements
    (Flow.Coercion.run_iff (methods_ok ok test) _ _ v),TypedPrimitive.raw]
  apply continue_eq
  rintro ⟨answer,t⟩
  cases answer with
  | normal x => cases x <;> rfl
  | _ => rfl

def scalar (d : Datum) : Code (Heap S) (Objects.Completion Number) :=
  fetch (TypedArrayWrite.scalar false d) fun
    | .normal (.number x) => .done (.normal x)
    | .typeError => .done .typeError
    | _ => .blocked "non-numeric conversion"

def numeric (d : Datum) (h : Heap S) : Option (Outcome S Number) := do
  match ← TypedArrayWrite.scalar false d with
  | .normal (.number x) => return (.normal x,h)
  | .typeError => return (.typeError,h)
  | _ => none

theorem scalar_effect (d : Datum) (h : Heap S) :
    effect (scalar d) h = numeric d h := by
  rw [scalar,numeric]
  apply lookup_eq
  intro r
  cases r with
  | normal x => cases x <;> rfl
  | _ => rfl

def number (fire : Dispatcher S Empty Empty) (test : V → Bool) (v : V) :=
  after (raw fire test v) scalar

theorem number_effect (ok : Dispatches machine fire call) (test : V → Bool) (v : V) (h : Heap S) :
    effect (number fire test v) h =
      Objects.Outcome.after (TypedPrimitive.raw (coercion call test) symbol h v) numeric :=
  after_effect (raw_effect ok test v h) scalar_effect

end JsProof.Test262.TypedTransferPlans
