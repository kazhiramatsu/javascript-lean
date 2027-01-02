import FlowDataViewBytesTransfer
import FlowClassOrdinaryGet
import FlowClassToPrimitiveExotic
import FlowLinearIsolate
import FlowLinearSnapshot
import Test262DataViewPrimitive

/-!
An ordinary two-level Get supplies each exotic or fallback hook. The
method call records the receiver and arguments before evaluating the
body, including on the allocating and exceptional branches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewPrimitiveComposition
open Objects Objects.DataViews DataViewPrimitive Flow.Linear
open DataViewBytes (World Event)
open DataViewFlow (Trace)
variable {p : DataViewPrimitive.Program} {w u : World} {id : ObjectId} {t : Test}
  {r : Reply} {e : Event} {ts : List Test} {events : List Event} {evidence : Evidence}
  {slot : Slot} {strict : Bool}


def reject : Flow.OrdinaryAccess.Dispatcher Log Empty Empty :=
  fun _ _ _ => .done .typeError

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine reject noGetter :=
  fun _ _ _ => Flow.Effect.Implements.done _

def get (id : ObjectId) (k : Key) :=
  Flow.OrdinaryAccess.get reject id k (.object id) 2

theorem get_eq (id : ObjectId) (k : Key) (h : ResultHeap) :
    effect (get id k) h = Objects.get noGetter h id k (.object id) 2 :=
  implementation_eq (Flow.OrdinaryAccess.get_iff dispatch ..) h

abbrev Method := Code ResultHeap (Objects.Completion Objects.Value)

def lookupHook (id : ObjectId) (k : Key) : Method :=
  (get id k).bind fun c => .read fun h => .write (record h (.get k)) (.done c)

theorem lookup_eq (id : ObjectId) (k : Key) (h : ResultHeap) :
    effect (lookupHook id k) h = DataViewPrimitive.read h id k := by
  rw [lookupHook,sequence,get_eq,DataViewPrimitive.read]
  cases Objects.get noGetter h id k (.object id) 2 <;> rfl

def invoke (p : Hooks) (fn self : Objects.Value) (args : List Objects.Value) : Method :=
  match fn with
  | .object i =>
    fetch (method p i) fun b =>
      .read fun h => .write (record h (.invoke i self args)) <|
        .read fun seen =>
          let result := applyBody seen self b
          .write result.2 (.done result.1)
  | _ => .blocked "expected a callable object"

theorem invoke_eq (p : Hooks) (fn self : Objects.Value)
    (args : List Objects.Value) (h : ResultHeap) :
    effect (invoke p fn self args) h = call p h fn self args := by
  cases fn with
  | object i =>
    unfold invoke call
    dsimp only
    rw [Flow.Linear.lookup]
    cases method p i <;> rfl
  | _ => rfl

def coercion (p : Hooks) : Flow.Coercion.Methods Log Empty Empty :=
  ⟨lookupHook,callable p,invoke p⟩

theorem models (p : Hooks) : Flow.Coercion.Models machine (coercion p) (ops p) := by
  constructor
  · intro i k h c u
    rw [runs_iff]
    change effect (lookupHook i k) h = some (c,u) ↔ _
    rw [lookup_eq]; exact Iff.rfl
  · intro _ _; rfl
  · intro fn self args h c u
    rw [runs_iff]
    change effect (invoke p fn self args) h = some (c,u) ↔ _
    rw [invoke_eq]; exact Iff.rfl

def convertIndex (p : Hooks) :=
  Flow.Coercion.run (coercion p) symbol (some .number) (.object 0)

theorem conversion_eq (p : Hooks) :
    effect (convertIndex p) (initial p) = convert p :=
  implementation_eq (Flow.Coercion.run_iff (models p) ..) _

theorem conversion_iff {p : Hooks} {r : Reply} :
    Trace (convertIndex p) (initial p) r.1 r.2 ↔ Converted p r :=
  Flow.VM.execution_iff.trans (Flow.Coercion.converts (models p))

end JsProof.Test262.DataViewPrimitiveComposition
