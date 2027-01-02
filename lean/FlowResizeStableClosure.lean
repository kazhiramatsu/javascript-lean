import Test262IteratorStableStage
import FlowLinearInline
import FlowLinearOptional
import FlowTypedCallbackBounded
import FlowTypedRABCell

/-! One closure implementation serves both the ordinary and typed
loops. Access the accumulator position only for folds and check the
callback receiver before exposing any data to its body. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeStable
open IteratorStable (Handler Query Expected Context converted increment collected resultId)
open IteratorResizeCallback (State Memory initial callbackId concrete)
open IteratorRegrow (Views)
open IteratorResize (Buffer Image Region)
open Flow.Linear (Code machine effect fetch require require_iff insist test isolate)
open Flow (Runs)
open Objects.ArrayCallback (Method Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Iteration
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {q : Query} {m : Method} {fn : Handler} {c : Context} {vs : Views}
  {s : Buffer} {e : Element} {le big : Bool} {b : Block}
  {i n : Nat} {v : V} {h t : Memory} {out : Trail State}
open IteratorStable (input append)
open Flow.Linear (continue_eq)


def returnCell (f : Handler) (d : Datum) (pos : V) : Code Memory (Objects.Completion V) :=
  match f with
  | .collect | .left | .right =>
    .read fun h => .write (append h d) (.done (.normal .undef))
  | .gather =>
    .read fun h =>
      insist (decide (pos = ArrayFrom.index h.extra.logRev.length)) <|
        fetch (increment d) fun y => .write (append h d) (.done (.normal (.primitive y)))
  | .thirds | .even | .high | .pair | .guardedEven =>
    fetch (f.test (.primitive d)) fun y => .done (.normal (.primitive (.flag y)))

theorem returned (f : Handler) (d : Datum) (pos : V) (h : Memory) :
    effect (returnCell f d pos) h = f.result h d pos := by
  cases f with
  | collect | left | right => rfl
  | gather =>
    rw [returnCell,effect,test,Handler.result]
    apply continue_eq;intro
    rw [Flow.Linear.lookup]
    rfl
  | thirds | even | high | pair | guardedEven =>
    rw [returnCell,Flow.Linear.lookup]
    rfl

def closure (q : Query) (arg : Objects.ArrayCallback.Invocation) : Code Memory (Objects.Completion V) :=
  insist (decide (arg.callback = .object callbackId ∧ arg.thisArg = .undef)) <|
    fetch (input q.method.folds arg.args) fun pair => returnCell q.fn pair.1 pair.2

theorem invoke (q : Query) (arg : Objects.ArrayCallback.Invocation) (h : Memory) :
    effect (closure q arg) h = q.invoke h arg := by
  rw [closure,test,Query.invoke]
  apply continue_eq;intro
  rw [Flow.Linear.lookup]
  apply continue_eq
  rintro ⟨d,pos⟩
  exact returned ..

end JsProof.Test262.ResizeStable
