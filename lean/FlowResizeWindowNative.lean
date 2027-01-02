import FlowTypedWindowNative
import FlowTypedRegionConversions
import Test262TypedRABWindowStage

/-! A slice snapshots a valid source. A subarray computes a relative
start even for an out-of-bounds view. Keep auto-length distinct from a
fixed zero count when passing arguments to the view constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeWindow
open IteratorResize (Buffer Image Region Name extent)
open IteratorRegrow (Views)
open TypedRABWindow (Query Output cut target request initial output sub)
open TypedRABCallback (home selected source)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span Method)
open Objects.Resizable (Block)
open Values (Datum)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le derived : Bool} {r : Region} {s t : Buffer}
  {b d : Block} {a : Span} {q : Query} {vs : Views} {m : Method}
open TypedRABWindow (ops input)
open TypedSpecies (resultId)

def port : Flow.TypedRanges.Port Unit where
  check := .done none
  number
    | .primitive .undef => .done (.normal .nan)
    | .primitive (.number n) => .done (.normal n)
    | _ => .blocked "expected a numeric index or undefined"
  scalar _ := .blocked "no scalar argument"

theorem models : Flow.TypedRanges.Models port ops := by
  refine ⟨fun _ => rfl,?_,fun _ _ => rfl⟩
  intro v h
  cases v with
  | object | symbol => rfl
  | primitive d => cases d <;> rfl

def capture (q : Query) (r : Region) (e : Element) (b : Block) :=
  Flow.TypedWindows.prepare port (r.record e b) (request q)

theorem capture_iff {out : Objects.Completion Span} :
    Trace (capture q r e b) initial out initial ↔
      Objects.TypedArrays.Window.Prepared ops (r.record e b) (request q) initial (out,initial) :=
  Flow.TypedWindows.prepare_iff models

def arguments (r : Region) (e : Element) : TypedRegionComposition.Steps Unit :=
  ⟨.done (.ok (r.offset*e.bytes)),r.count.map fun n => .done (.ok n)⟩

theorem converts (r : Region) (e : Element) (b : Block) :
    TypedRegionComposition.Implements (arguments r e) (input r e b) := by
  refine ⟨fun _ => rfl,?_⟩
  unfold arguments input
  dsimp only
  cases r.count with
  | none => exact True.intro
  | some n => exact fun _ => rfl

def view (r : Region) (e : Element) (b : Block) :=
  TypedRegionComposition.construct (input r e b) resultId (arguments r e)

theorem view_iff {out : Except Objects.TypedArrays.Region.Fault Witness} :
    Trace (view r e b) () out () ↔
      Objects.TypedArrays.Region.Constructed (input r e b) resultId () (out,()) :=
  TypedRegionComposition.construct_iff (converts r e b)

end JsProof.Test262.ResizeWindow
