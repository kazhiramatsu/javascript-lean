import FlowTypedRangePrepare
import FlowTypedTransferConvert
import Test262TypedRangeRealm

/-! For either element content type, the hooks run through the same
ordinary and symbol accesses. Only a normal primitive is converted to
a scalar. The fresh length read can observe effects of earlier hooks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeComposition
open TypedRange
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open TypedTransferPlans (raw raw_effect number number_effect coercion)
open TypedPrimitiveComposition (after after_effect)
variable {S : Type} {fire : Dispatcher S Empty Empty} {hooks : Objects.Calls S}

def scalar (big : Bool) (x : Datum) : Code (Heap S) (Objects.Completion Datum) :=
  fetch (TypedArrayWrite.scalar big x) .done

theorem scalar_effect (big : Bool) (x : Datum) (h : Heap S) :
    effect (scalar big x) h = (do return (← TypedArrayWrite.scalar big x,h)) := by
  rw [scalar]
  apply Flow.Linear.lookup_eq; intro; rfl

def port (size : Heap S → Option Nat) (fire : Dispatcher S Empty Empty) (test : V → Bool)
    (big : Bool) : Port S where
  check := .read fun h => .done (size h)
  number := number fire test
  scalar x := after (raw fire test x) (scalar big)

theorem models (ok : Dispatches Flow.Linear.machine fire hooks)
    (size : Heap S → Option Nat) (test : V → Bool) (big : Bool) :
    Models (port size fire test big) (operations size (coercion hooks test) big) :=
  ⟨fun _ => rfl,number_effect ok test,
    fun v h => after_effect (raw_effect ok test v h) (scalar_effect big)⟩

def step (size : Heap S → Option Nat) (fire : Dispatcher S Empty Empty) (test : V → Bool)
    (big : Bool) (q : Request) := prepare (port size fire test big) q

theorem step_iff (ok : Dispatches Flow.Linear.machine fire hooks)
    (size : Heap S → Option Nat) (test : V → Bool) (big : Bool)
    {q : Request} {h t : Heap S} {out : Objects.Completion Command} :
    Trace (step size fire test big q) h out t ↔
      Objects.TypedArrays.Ranges.Runs (operations size (coercion hooks test) big) h q (out,t) :=
  prepare_iff (models ok size test big)

def callable (v : V) := decide (v = .object 1 ∨ v = .object 2)

def dispatch : Dispatcher (List Event) Empty Empty := fun fn self args =>
  if args = [] ∧ self = .object blank then
    if fn = 1 then .read fun h => .write (emit h .valueOf) (.done (.normal self))
    else if fn = 2 then .read fun h =>
      .write (emit h .tag) (.done (.normal (str "[object Object]")))
    else .done .typeError
  else .done .typeError

theorem dispatches : Dispatches Flow.Linear.machine dispatch call := by
  intro fn self args h v t
  rw [Flow.Linear.runs_iff]
  unfold dispatch call
  dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

def normal (k : Family) (size : Option Nat) := step (fun _ => size) dispatch callable (isBig k)

theorem normal_iff {k : Family} {size : Option Nat} {q : Request} {h t : Memory}
    {out : Objects.Completion Command} :
    Trace (normal k size q) h out t ↔
      Objects.TypedArrays.Ranges.Runs (operations (fun _ => size) ordinary (isBig k)) h q (out,t) :=
  step_iff dispatches _ callable _

end JsProof.Test262.TypedRangeComposition
