import FlowTypedCallbackBounded
import FlowLinearOptional
import FlowLinearGuard
import FlowDataViewEvents
import FlowClassLinearScope
import Test262IteratorResizeCallback
import Test262TypedRABCallback

/-! One closure extracts the accumulator or ordinary argument as
specified by the callback, records its observed cell, marks the resize
at the selected call and returns the requested value. The typed method
shares this closure without granting it access to the destination. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeClosure
open IteratorResizeCallback
open IteratorResize (written extent)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element Witness)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open TypedArrayResize (format)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {e : Element} {le big derived : Bool} {before after : Block} {c : Case}
  {arg : Objects.ArrayCallback.Invocation} {z : Trail IteratorResizeCallback.State}
open Flow.Linear (insist fetch test lookup continue_eq)
open GeneratorMeta (V)
open IteratorResize (Change)

def body (big : Bool) (f : Handler) (change : Change) (arg : Objects.ArrayCallback.Invocation) :
    Code Memory (Objects.Completion V) :=
  insist (decide (arg.callback = .object callbackId)) <|
    fetch (f.cell arg.args) fun cell =>
      fetch (normalize cell) fun datum =>
        .read fun h => .write {h with extra := h.extra.push change datum}
          (.done (.normal (f.answer.value big cell)))

theorem body_eq (big : Bool) (f : Handler) (change : Change) (arg : Objects.ArrayCallback.Invocation) (h : Memory) :
    effect (body big f change arg) h = handle big f change h arg := by
  rw [body,test,handle]
  apply continue_eq; intro
  rw [Flow.Linear.lookup]
  apply continue_eq; intro
  rw [Flow.Linear.lookup]
  rfl

def ordinary (big : Bool) : Entry.Body IteratorResizeCallback.State Case :=
  fun c => body big c.handler c.change

theorem ordinary_ok (c : Case) (big : Bool) :
    Entry.Implements (ordinary big) c (c.ops big) :=
  body_eq big c.handler c.change

def visible : Flow.Linear.Cell TypedRABCallback.Memory Memory where
  get := TypedRABCallback.project
  put h t := ⟨t.nodes,⟨t.extra,h.extra.output⟩⟩
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def typed (big : Bool) : Entry.Body TypedRABCallback.State Case :=
  fun c arg => visible.embed (ordinary big c arg)

theorem typed_eq (c : Case) (big : Bool) (arg : Objects.ArrayCallback.Invocation) (h : TypedRABCallback.Memory) :
    effect (typed big c arg) h = TypedRABCallback.invoke c big h arg := by
  rw [typed,Flow.Linear.Cell.embedded,ordinary,body_eq,TypedRABCallback.invoke]
  rw [show visible.get h = TypedRABCallback.project h from rfl]
  cases handle big c.handler c.change (TypedRABCallback.project h) arg <;> rfl

theorem typed_ok (c : Case) (big : Bool) :
    Entry.Implements (typed big) c (TypedRABCallback.machine c big).loop.ops :=
  typed_eq c big

theorem destination_unchanged {s t : TypedRABCallback.Memory} {result : Objects.Completion V}
    (ran : DataViewFlow.Trace (typed big c arg) s result t) : t.extra.output = s.extra.output := by
  have eq := Flow.Linear.trace_iff.mp ran
  rw [typed_eq] at eq
  exact (TypedRABCallback.invoke_source eq).2

end JsProof.Test262.ResizeClosure
