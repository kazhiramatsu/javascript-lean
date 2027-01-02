import FlowResizeProbeCall
import FlowResizeCoercion

/-! Execute the receiver's actual exotic-to-ordinary conversion.
The profile maps an unsupported conversion to a type error at the
incoming state. A supported conversion keeps its resulting heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeProbe
open IteratorResize (Image Region owner extent)
open IteratorSearch (Case Edit argument entry update)
open IteratorResizeCallback (Memory)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Method truncate)
open Objects.TypedArrays.Search (Input Backing Invoked)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open TypedSearchComposition (invoke OffsetPlan Snapshots)
open DataViewFlow (Trace)
variable {e : Element} {le last : Bool} {before after b : Block} {r : Region}
  {c : Case} {h t : Memory} {a : Edit} {m : Method}
open TypedRABProbe (input backing Answer)
open Flow.Linear (onBlocked)

def offset (a : Edit) : OffsetPlan Memory :=
  onBlocked ((ResizeAt.convert a (.object argument)).bind fun result =>
    .done (result.map some)) (.done .typeError)

theorem offset_eq (a : Edit) (h : Memory) :
    effect (offset a) h = some (TypedRABProbe.convert a h) := by
  rw [offset,onBlocked,effect,Flow.Linear.resume_effect,Flow.Linear.sequence,
    ResizeAt.convert_eq,TypedRABProbe.convert]
  cases a.convert h (.object argument) with
  | none => rfl
  | some pair => cases pair; rfl

def argumentPlan (c : Case) (last : Bool) : OffsetPlan Memory :=
  if last then offset c.change else .done (.normal (c.fromIndex.map truncate))

theorem argument_eq :
    effect (argumentPlan c last) h = some ((input c e le before after last).convert h) := by
  cases last with
  | false => rfl
  | true => exact offset_eq c.change h

def Trial (c : Case) (e : Element) (le : Bool) (before after : Block) (last : Bool) :=
  Observed c.region e before (backing c e) (input c e le before after last)
    (argumentPlan c last) IteratorSearch.start
    (.normal (.primitive (c.assertion last).expected)) (entry last)

theorem trial_iff :
    Trial c e le before after last ↔ Answer c e le before after last :=
  observed_iff (p:=input c e le before after last) argument_eq

end JsProof.Test262.ResizeProbe
