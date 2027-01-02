import FlowTypedCtorNewData
import FlowTypedCtorBufferHook
import Test262TypedCtorIndex

/-! Read the three original table entries independently. Object-valued
indices use the exotic conversion dispatch and preserve its exact Get/Call log. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndexComposition
open TypedCtorIndex
open Objects.TypedArrays (Element)
open Objects.ArrayCallback.Dense (Table.atRow)
open TypedArrayStates (bufferId targetId)
open TypedArrayFamily (Factory Features address)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
variable {e : Element} {x : Values.Number} {r : Row} {p : TypedCtorIndex.Program}
  {i n : Nat} {b : Backing} {le : Bool}
variable {xs : List Row} {h : Hooks} {text : Bool} {a : Operand}

def field (xs : List Row) (i k : Nat) (v : Objects.Value) : Code Unit Unit :=
  executeAt (TypedIntrinsic.read noCall (5+i) (Objects.Assign.indexKey k) 1)
    (items xs) (.normal v) (items xs)

theorem field_iff {k : Nat} {v : Objects.Value} : Trace (field xs i k v) () () () ↔
    Objects.Get noCall (items xs) (5+i) (Objects.Assign.indexKey k) (.object (5+i)) 1
      (.normal v,items xs) := by
  rw [field,executeAt_iff,Trace,Flow.VM.execution_iff,TypedIntrinsic.read_iff]

def fields (xs : List Row) (i : Nat) (r : Row) : Code Unit Unit :=
  (field xs i 0 r.input.value).bind fun _ =>
  (field xs i 1 (TypedArrayBrands.number r.expected)).bind fun _ =>
  field xs i 2 (.primitive (.text r.label))

theorem fields_iff : Trace (fields xs i r) () () () ↔ r.Fields xs i := by
  rw [fields,followed,field_iff,followed,field_iff,field_iff]
  exact Iff.rfl

def hook (h : Hooks) (text : Bool) :
    Code DataViewPrimitive.ResultHeap (Objects.Completion Objects.Value) :=
  Flow.Coercion.run (Flow.Coercion.methods (DataViewPrimitive.ops (h.projection text)))
    DataViewPrimitive.symbol (some .number) (.object 0)

theorem hook_log (h : Hooks) (text : Bool) :
    Flow.Linear.effect (hook h text) (DataViewPrimitive.initial (h.projection text)) =
      some (h.output text) :=
  Flow.Linear.runs_iff.mp ((Flow.Coercion.converts (Flow.Coercion.models machine
    (DataViewPrimitive.ops (h.projection text)))).mpr (h.called text))

def numeric (h : Hooks) : Operand → Code Unit Values.Number
  | .literal d => fetch (ArrayScripts.primitiveNumber d) .done
  | .object s =>
    (isolate (DataViewPrimitive.initial (h.projection s)) (hook h s)).bind fun reply =>
    match reply.1 with
    | .normal (.primitive (.number value)) => .done value
    | _ => .blocked "expected a numeric conversion result"

theorem numeric_iff : Trace (numeric h a) () x () ↔ Numeric h a x := by
  rw [← TypedCtorIndex.numeric_iff]
  cases a with
  | literal d =>
    rw [numeric,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_done,and_iff_left rfl]
    exact Iff.rfl
  | object s =>
    rw [numeric,Trace,Flow.Linear.trace_iff,Flow.Linear.sequence,Flow.Linear.isolate_eq,hook_log]
    change some (Values.Number.ofNat (h.argument s),()) = some (x,()) ↔
      some (Values.Number.ofNat (h.argument s)) = some x
    constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.TypedCtorIndexComposition
