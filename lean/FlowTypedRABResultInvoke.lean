import Test262TypedRABResultStage
import FlowResizeStableGate
import FlowResizeCallbackTarget

/-! Embed the original callback in the heap with a destination
column. Its invocation cannot modify the destination. Only the
typed-array traversal may emit values to that column. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeResults
open TypedRABResult (Operation Query callback inputs result plan Reads StoredResult Order Equality)
open TypedRABCallback (Memory initial sink)
open IteratorRegrow (Views)
open IteratorResize (Buffer Region Image)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow.Callback
open Flow (Runs)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open ByteConversions (Column atIndex)
open DataViewFlow (Trace)
variable {q : Query} {op : Operation} {vs : Views} {e : Element} {le big derived : Bool}
  {b : Block} {r : Region} {s : Buffer} {i n : Nat} {xs ys : Column}
  {t : Trail TypedRABCallback.State}

def body : Entry.Body TypedRABCallback.State Operation :=
  fun op arg => ResizeClosure.visible.embed (ResizeStable.closure (callback op) arg)

theorem body_eq (op : Operation) (arg : Objects.ArrayCallback.Invocation) (h : Memory) :
    effect (body op arg) h = TypedRABResult.invoke op h arg := by
  rw [body,Flow.Linear.Cell.embedded,ResizeStable.invoke,TypedRABResult.invoke]
  rw [show ResizeClosure.visible.get h = TypedRABCallback.project h from rfl]
  cases (callback op).invoke (TypedRABCallback.project h) arg <;> rfl

theorem unchanged {arg : Objects.ArrayCallback.Invocation} {h t : Memory}
    {answer : Objects.Completion V} (run : Trace (body op arg) h answer t) :
    t.extra.output = h.extra.output := by
  have eq := Flow.Linear.trace_iff.mp run
  rw [body_eq] at eq
  obtain ⟨_,_,_,_,_,_,frame⟩ := TypedRABResult.invoked eq
  exact frame

def loop (op : Operation) (r : Region) (s : Buffer) (big : Bool) (n : Nat) :=
  let p := plan op r s big n
  Flow.Linear.Port.resolve Entry.heap (Entry.respond body)
    (Typed.walk op p.hooks.get p p.loop.begin 0 p.length)

def scan (op : Operation) (r : Region) (s : Buffer) (big : Bool) (n : Nat) :
    Code Unit (Trail TypedRABCallback.State) :=
  (isolate ⟨initial,[]⟩ (loop op r s big n)).bind fun pair =>
    .done ⟨pair.1,pair.2.heap,pair.2.log.reverse⟩

theorem scan_iff : Trace (scan op r s big n) () t () ↔
    let p := plan op r s big n
    Objects.TypedArrays.Callback.Traversal p initial p.loop.begin 0 t := by
  let p := plan op r s big n
  have supports : Typed.Supports body op p.hooks.get p :=
    ⟨fun _ _ _ => rfl,body_eq op⟩
  change _ ↔ Objects.TypedArrays.Callback.Traversal p initial p.loop.begin 0 t
  rw [← Typed.trace_iff supports,Typed.Trace]
  have closed : Trace (loop op r s big n) ⟨initial,[]⟩ t.result ⟨t.heap,t.events.reverse⟩ ↔
      Flow.VM.Trace (Entry.machine body).expand
        (Flow.VM.start (Typed.walk op p.hooks.get p p.loop.begin 0 p.length) ⟨initial,[]⟩)
        (Flow.VM.start (.done t.result) ⟨t.heap,t.events.reverse⟩) := Flow.Linear.Port.resolve_trace
  rw [← closed,Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,scan,Runs.bind_iff]
  constructor
  · rintro ⟨⟨answer,h⟩,_,seen,done⟩
    cases done
    dsimp only
    rw [List.reverse_reverse]
    exact (Flow.Linear.isolate_iff.mp seen).1
  · intro run
    refine ⟨(t.result,⟨t.heap,t.events.reverse⟩),(),Flow.Linear.isolate_iff.mpr ⟨run,rfl⟩,?_⟩
    dsimp only
    rw [List.reverse_reverse]
    exact .done

end JsProof.Test262.ResizeResults
