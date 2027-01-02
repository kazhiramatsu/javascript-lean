import FlowResizeCallbackStore

/-! Typed iteration performs Get even for newly out-of-bounds cells.
Run the checks against the returned trail, including output cells for
map and the exact sequence of normalized callback arguments. -/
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
open TypedArrayFactoryComposition (required)
open TypedRABCallback (assertion assertion_iff accepts count small)
variable {out : Trail TypedRABCallback.State}
  {read : Typed.Read TypedRABCallback.State}

def checks (c : Case) (big : Bool) (out : Trail TypedRABCallback.State) :
    Code Unit Unit :=
  require (out.heap.extra.source.logRev.reverse = c.values) <|
  require (out.heap.extra.source.resized = true) <|
  require (out.events.length = c.length ∧ c.values.length = c.length) <|
  require (out.heap.extra.output.reverse.length = count c) <|
  require (out.heap.extra.output.reverse.all (small big) = true) <|
    match out.result with
    | .normal v => require (accepts c.method v c.result = true) (.done ())
    | _ => .blocked "abrupt typed callback"

def TypedRun (c : Case) (big : Bool) (read : Typed.Read TypedRABCallback.State)
    (out : Trail TypedRABCallback.State) :=
  Typed.Trace (typed big) c read (TypedRABCallback.machine c big) TypedRABCallback.initial out ∧
    DataViewFlow.Trace (checks c big out) () () ()

theorem typed_iff (supported :
    Typed.Supports (typed big) c read (TypedRABCallback.machine c big)) :
    TypedRun c big read out ↔ TypedRABCallback.Verified c big out := by
  have bound : (TypedRABCallback.machine c big).length ≤ Objects.Arrays.maxLength :=
    Nat.le_trans c.bound (by decide)
  rw [TypedRun,checks,required,required,required,required,required]
  constructor
  · rintro ⟨step,values,resized,counted,cells,scalar,asserted⟩
    refine ⟨(Typed.run_iff supported bound).mp step,(Typed.trace_iff supported).mp step,
      values,resized,counted,cells,scalar,?_⟩
    cases result : out.result <;> rw [result] at asserted
    · exact ⟨_,rfl,assertion_iff.mp (required.mp asserted).1⟩
    · cases Flow.VM.execution_iff.mp asserted
    · cases Flow.VM.execution_iff.mp asserted
  · intro ok
    obtain ⟨v,result,check⟩ := ok.result
    refine ⟨(Typed.trace_iff supported).mpr ok.trace,ok.values,ok.resized,ok.allIndices,
      ok.cells,ok.scalars,?_⟩
    rw [result]
    exact required.mpr ⟨assertion_iff.mpr check,.refl⟩

theorem typed_logical : TypedRun c big (fun h i => TypedRABCallback.read c big h i) out ↔
    TypedRABCallback.Verified c big out :=
  typed_iff ⟨fun _ _ _ => rfl,typed_ok c big⟩

theorem typed_physical (store : Storage c e le before after) :
    TypedRun c (format e).big (current c e le before after) out ↔
    TypedRABCallback.Verified c (format e).big out := typed_iff (reads store)

end JsProof.Test262.ResizeClosure
