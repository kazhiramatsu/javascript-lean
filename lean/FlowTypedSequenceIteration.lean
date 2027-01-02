import FlowClassSpreadAccess
import FlowClassLinearFallback
import FlowTypedArrayMember
import ObjectTypedStaticLaws

/-! IteratorToList for typed constructors and %TypedArray%.from. Capture
next once. Each subsequent pull has independent next, done and value
effects. A missing effect stays outside the JS completion domain. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedSequence
open Linear (Code effect machine emit fetch sequence)
open Objects (ObjectId Key Heap)
open Objects.TypedArrays.Static (Context Frame End Phase Ops Operation Action)
open Objects.TypedArrays
open Objects.Assignment.Closing (Hooks)
open Objects.Iteration (Record Move)
open Test262.TypedIntrinsic (read read_iff dispatch dispatches)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {hooks : Hooks S}
  {ctx : Context} {p q : Frame} {out : End S} {i : ObjectId} {fuel : Nat}
open Objects.Keyed.Constructor (nextKey Reason)

def get (hooks : Hooks S) (i : ObjectId) (key : Key) : Code (Heap S) (Objects.Completion Objects.Value) :=
  .read fun h => read hooks.call i key h.nodes.length

theorem get_effect (hooks : Hooks S) (i : ObjectId) (key : Key) (h : Heap S) :
    effect (get hooks i key) h =
      Objects.get hooks.call h i key (.object i) h.nodes.length := by
  rw [get,effect,Test262.TypedIntrinsic.read]
  exact Linear.effect_of_implements
    (OrdinaryAccess.get_iff (dispatches hooks.call) i key (.object i) h.nodes.length) h

def capture (hooks : Hooks S) (i : ObjectId) : Code (Heap S) (Objects.Completion Record) :=
  (get hooks i nextKey).bind fun answer => .done (answer.map fun f => ⟨i,f⟩)

theorem capture_effect (hooks : Hooks S) (i : ObjectId) (h : Heap S) :
    effect (capture hooks i) h = Objects.Iteration.direct hooks h i := by
  rw [capture,sequence,get_effect,Objects.Iteration.direct]
  cases Objects.get hooks.call h i nextKey (.object i) h.nodes.length with
  | none => rfl
  | some pair => cases pair; rfl

def classify : Except (Spread.End (Option Reason)) Objects.Value → Code (Heap S) Move
  | .ok v => .done (.item v)
  | .error .exhausted => .done .exhausted
  | .error (.abrupt atOp (some why)) => .done (.failed atOp why)
  | .error (.abrupt _ none) => .blocked "unsupported iterator effect"

def advance (hooks : Hooks S) (r : Record) : Code (Heap S) Move :=
  (Iteration.nextValue (Objects.Iteration.operations hooks true r.iterator 0) r).bind classify

theorem advance_effect (hooks : Hooks S) (r : Record) (h : Heap S) :
    effect (advance hooks r) h = Objects.Iteration.step hooks true r h := by
  rw [advance,sequence,Iteration.next_effect,Objects.Iteration.step]
  cases Spread.stepValue (Objects.Iteration.operations hooks true r.iterator 0) r h with
  | item => rfl
  | stop exit t =>
    cases exit with
    | exhausted => rfl
    | abrupt atOp why => cases why <;> rfl

theorem advance_iff {r : Record} {value : Move} :
    VM.Trace Linear.expansion (VM.start (advance hooks r) h) (VM.start (.done value) t) ↔
      Objects.Iteration.Moved hooks true r h (value,t) := by
  rw [Linear.trace_iff,advance_effect,Objects.Iteration.step_iff]

end JsProof.Flow.TypedSequence
