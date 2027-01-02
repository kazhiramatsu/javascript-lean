import FlowResizeSliceClone
import FlowResizeWindowSpecies
import Test262TypedRABSlice

/-! Constructor selection succeeds before a possible source
validation error. In both branches obtain the exact species result
and keep the new capacity through the final source recheck. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSlice
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Span}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedRABSlice (factory current verdict output Piece Query)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedRABCallback (home selected)
open Objects.TypedArrays.Window (Invoked Transfer)
variable {d : Bool} {piece : Piece} {q : Query} {want : Option (List Values.Datum)}
  {xs ys : List Query}
open Objects.TypedArrays.Species (Produced)
variable {out : Objects.Completion Transfer}

def make (e : Element) (a : Span) :=
  returning 2 (.size a.count) (fresh e a.count) id

theorem makes (e : Element) (a : Span) (t : Block) :
    Flow.TypedSpecies.ImplementsBuilder machine (factory e a.count t.size) (make e a) :=
  returning_ok 2 (.size a.count) (fresh e a.count) id

def produce (r : Region) (a : Span) (e : Element) (b t : Block) :=
  Flow.TypedSpecies.produce (factory e a.count t.size) fire (make e a)
    (current r e b) (.size a.count)

theorem produced_iff :
    Trace (produce r a e b t) (home d) (.normal (fresh e a.count)) (selected d) ↔
      Produced (factory e a.count t.size) (current r e b) (.size a.count) (home d)
        (.normal (fresh e a.count),selected d) :=
  Flow.TypedSpecies.produced dispatches (makes e a t)

def invoke (r : Region) (a : Span) (e : Element) (b t : Block) :=
  Flow.TypedWindows.invoke (factory e a.count t.size) fire (make e a) (current r e b) a

theorem invoked_iff :
    Trace (invoke r a e b t) (home d) out (selected d) ↔
      Invoked (factory e a.count t.size) (current r e b) a (home d) (out,selected d) :=
  Flow.TypedWindows.invoked dispatches (makes e a t)

end JsProof.Test262.ResizeSlice
