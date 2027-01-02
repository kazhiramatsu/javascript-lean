import FlowTypedInPlaceLengthCounter
import FlowTypedReverseRegion
import FlowTypedSortOrder

/-! Count the indexed work of the native operation. Only the sort
script compares two aliases after observing the counter. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceLengthComposition
open TypedInPlaceLength
open TypedArrayFamily (Factory Features)
open Objects.TypedArrays (Element Witness)
open Objects.Assign (lengthKey)
open TypedArrayStates (target)
open TypedCallbackLength (Shadow installed parent concrete ownBase)
open GeneratorMeta (num)
open ByteConversions (Column)
open DataViewFlow (Trace)
open Flow.Linear (Code)
variable {e : Element} {w : Witness} {le : Bool} {area : TypedInPlaceLength.Area}
  {s t : Objects.DataViews.History} {xs : Column} {a b i n : Nat} {p : TypedInPlaceLength.Program}
open TypedSortComposition (create create_iff Opened opened_iff sorted_iff)
open TypedReverseComposition (Entry entry_iff)
open TypedSwapComposition (reversed_iff Pairs)

def Reverse (xs : Column) (e : Element) (le : Bool) (observed : Nat) :=
  let w := receiver xs e
  Entry w ∧ ∃ s t, Trace (create true xs e .passthrough le) () (xs,s) () ∧
    TypedSwapComposition.Reversed w le xs.length xs.length (TypedReverse.row xs) s t target ∧
    Pairs w le xs.length 0 s t ∧ 0 = observed

theorem reverse_iff : Reverse xs e le a ↔ Reversed xs e le a := by
  unfold Reverse Reversed
  dsimp only
  exact and_congr entry_iff (exists_congr fun _ => exists_congr fun _ =>
    and_congr create_iff (and_congr reversed_iff watched_iff))

def SortRun (xs : Column) (e : Element) (le : Bool) (observed : Nat) :=
  let w := receiver xs e
  let q := ((TypedColumn.input true xs).sample e).request
  Opened .omitted (q.layout e .passthrough) (q.capacity e) ∧
    ∃ ys s t, Trace (create true xs e .passthrough le) () (ys,s) () ∧
    TypedSortComposition.Sorted w le .omitted ys (task xs e).expected s t (.normal target) ∧
    Trace (passes ys.length (task xs e).expected.length) 0 () observed ∧
    Trace compare (current e observed) () (current e 3)

theorem sort_iff : SortRun xs e le a ↔ Sorted xs e le a := by
  unfold SortRun Sorted
  dsimp only
  exact and_congr opened_iff (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr create_iff (and_congr sorted_iff
      (and_congr passes_iff compared_iff)))

def Runs (p : TypedInPlaceLength.Program) (le : Bool) (e : Element) :
    TypedInPlaceLength.Area → Prop
  | .reverse => Reverse p.xs e le p.count
  | .sort => SortRun p.xs e le p.count

theorem runs_iff : Runs p le e area ↔ Done p.xs e le p.count area := by
  cases area with
  | reverse => exact reverse_iff
  | sort => exact sort_iff

end JsProof.Test262.TypedInPlaceLengthComposition
