import FlowResizeCoercion
import FlowTypedWindowPrepare
import Test262TypedRABSpan

/-! The ordinary range port converts either the start or the end by
invoking the argument's valueOf. A primitive argument cannot update
the resize phase. Capture the witness length before either coercion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpan
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Request Method Span Prepared)
open Objects.Resizable (Block)
open IteratorResize (Region Buffer extent written)
open IteratorResizeCallback (State Memory cells)
open IteratorSearch (Edit argument update)
open TypedRABSpan (Side Piece ops request cut)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Edit}
  {m : Method} {p : Side} {b t : Block} {c : Piece} {n : Nat}
open Flow.TypedRanges (Port Models)
open Flow.TypedWindows (prepare prepare_iff)

def port (a : Edit) : Port IteratorResizeCallback.State where
  check := .done none
  number v := (ResizeAt.primitive a v).bind fun
    | .normal (.primitive (.number x)) => .done (.normal x)
    | _ => .blocked "expected a numeric index"
  scalar _ := .blocked "no scalar argument"

theorem models (a : Edit) : Models (port a) (ops a) := by
  refine ⟨fun _ => rfl,?_,fun _ _ => rfl⟩
  intro v h
  dsimp only [port,ops]
  rw [Flow.Linear.sequence,ResizeAt.primitive,
    Flow.Linear.effect_of_implements (Flow.Coercion.run_iff (ResizeAt.models a) _ _ _)]
  cases Objects.Conversion.Exotic.run a.methods Symbols.Constant.toPrimitive.id h (some .number) v with
  | none => rfl
  | some out =>
    rcases out with ⟨(((_ | _ | _ | _ | _ | _) | _ | _) | _ | _),_⟩ <;> rfl

def Converted (a : Edit) :=
  Trace (ResizeAt.primitive a (.object argument)) IteratorSearch.start
    (.normal (.primitive (.number a.value))) (update IteratorSearch.start)

theorem converted_iff : Converted a ↔ TypedRABSpan.Converted a := ResizeAt.primitive_iff

def Captured (a : Edit) (w : Witness) (q : Request) (span : Span) :=
  Trace (prepare (port a) w q) IteratorSearch.start (.normal span) (update IteratorSearch.start)

theorem captured_iff {w : Witness} {q : Request} {x : Span} :
    Captured a w q x ↔ Prepared (ops a) w q IteratorSearch.start
      (.normal x,update IteratorSearch.start) := prepare_iff (models a)

end JsProof.Test262.ResizeSpan
