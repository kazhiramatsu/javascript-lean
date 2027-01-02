import FlowResizeLocateSearch
import FlowResizeLocateJoin
import FlowTypedRABSequenceBatch

/-! Borrowed Array methods share one indexed-property implementation.
An out-of-bounds receiver in this branch still supplies a zero length. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeLocate
open IteratorResizeCallback (Memory initial concrete emitted cells)
open IteratorResize (Buffer Region Image owner)
open IteratorRegrow (Views)
open IteratorLocate (plan ops Call)
open Flow.Linear (Code machine effect require fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate Method)
open Values (Number Datum Text)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le big raises : Bool} {r : Region} {b : Block} {s : Buffer}
  {vs : Views} {h t : Memory} {v : V} {val : Datum} {m : Method}
  {needle : Option Nat} {off : Option Number} {expected : Text}
open IteratorLocate (Query Inspected Correct)
variable {c : Call Nat} {q : Query}

def query (r : Region) (s : Buffer) (big : Bool) : Call Nat → Code Unit Unit
  | .search m v n d => search r s big m v n d
  | .join want => join r s big want

theorem query_iff (small : s.size ≤ 8) :
    Trace (query r s big c) () () () ↔ Correct r s big c := by
  cases c with
  | search => exact search_iff small
  | join => exact join_iff small

def Inspect (vs : Views) (e : Element) (le : Bool) (s : Buffer) (b : Block) (q : Query) :=
  Image e le s b ∧ Available (vs.get q.view) s e le b ∧ ResizeAt.Helpers e ∧
    Trace (query (vs.get q.view) s (format e).big q.call) () () ()

theorem inspect_iff : Inspect vs e le s b q ↔ Inspected vs e le s b q :=
  ⟨fun ⟨image,access,helper,ran⟩ =>
      ⟨image,available_iff.mp access,ResizeAt.helpers_iff.mp helper,(query_iff image.bound).mp ran⟩,
    fun ok => ⟨ok.stored,available_iff.mpr ok.access,ResizeAt.helpers_iff.mpr ok.helperValue,
      (query_iff ok.stored.bound).mpr ok.result⟩⟩

def lens (vs : Views) : ResizeSequence.Lens (IteratorLocate.engine vs) where
  inspect := Inspect vs
  code e s q := query (vs.get q.view) s (format e).big q.call
  realizes := inspect_iff
  runs _ inspected := inspected.2.2.2

end JsProof.Test262.ResizeLocate
