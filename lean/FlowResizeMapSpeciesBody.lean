import FlowTypedCallbackBounded
import FlowTypedCallbackCalled
import FlowTypedRABHelper
import Test262TypedRABMapSpecies

/-! The four calls retain the original map length. The callback checks
the receiver and the ascending index even if the current value is undefined. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeMapSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open IteratorResizeCallback (concrete normalize emitted)
open TypedRABMapSpecies (Scenario Memory callback initial load event shape)
open Objects.ArrayCallback (Trail)
open TypedArrayResize (format)
open Flow.Callback (Typed.Supports)
variable {e : Element} {le big d : Bool} {r : Scenario}
  {b t : Block} {i : Nat} {out : Trail TypedRABMapSpecies.State} {v : V}
open Flow.Linear (require_eq fetch lookup_eq continue_eq)

def body : Flow.Callback.Entry.Body TypedRABMapSpecies.State Bool := fun kind arg =>
  require (arg.callback = .object callback) <|
    match arg.args with
    | [x,k,.object 0] =>
      .read fun h =>
        require (k = Objects.ArrayCallback.indexValue h.extra.seen.length) <|
          fetch (normalize x) fun value =>
            .write {h with extra:={h.extra with seen:=value::h.extra.seen}}
              (.done (Objects.Completion.normal (emitted kind 0)))
    | _ => .blocked "invalid callback arguments"

theorem body_eq (big : Bool) (arg : Objects.ArrayCallback.Invocation) (h : Memory) :
    effect (body big arg) h = TypedRABMapSpecies.invoke big h arg := by
  rw [body,require_eq,TypedRABMapSpecies.invoke]
  apply continue_eq; intro
  rcases arg.args with _|⟨x,_|⟨k,_|⟨v,tail⟩⟩⟩ <;> try rfl
  cases v with
  | primitive | symbol => rfl
  | object id =>
    cases id with
    | succ => rfl
    | zero =>
      cases tail with
      | cons => rfl
      | nil =>
        change effect (require (k = Objects.ArrayCallback.indexValue h.extra.seen.length)
          (fetch (normalize x) fun value =>
            .write {h with extra:={h.extra with seen:=value::h.extra.seen}}
              (.done (Objects.Completion.normal (emitted big 0))))) h = _
        rw [require_eq]
        apply continue_eq; intro
        exact lookup_eq fun _ => rfl

end JsProof.Test262.ResizeMapSpecies
