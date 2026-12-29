import Test262TypedInPlaceLengthGetter
import Test262TypedSortPlan

/-!
Invoke the byte-backed method on an actual passthrough construction. The two
sort index passes and all four accesses of each reverse step preserve the
counter. Only the later harness comparisons invoke the getter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)
open Assign (lengthKey)
open TypedCallbackLength (Shadow installed parent concrete ownBase)
open TypedCallbackLength.Read (namedDescriptor fixedFactory counter proto view)
open TypedArrayIndex (Classified)
open Properties (Applied)
open TypedColumn (ready built witness input normalize)

def receiver (xs : Column) (e : Element) := witness true xs e .passthrough
def task (xs : Column) (e : Element) : TypedSort.Row :=
  let ys := (normalize e xs).bind (TypedArrays.Order.order (TypedSort.Comparator.omitted.keyer e))
  ⟨xs,.once,ys.getD []⟩

def accepted (xs : Column) (e : Element) : Area → Bool
  | .reverse => ready true xs e && decide (normalize e xs = some xs ∧ xs.length ≤ 64)
  | .sort => TypedSort.valid true e (task xs e)

def Reversed (xs : Column) (e : Element) (le : Bool) (observed : Nat) :=
  let w := receiver xs e
  TypedReverse.Opened w ∧ ∃ s t,
    TypedColumn.Built true xs xs e .passthrough le s ∧
    Complete w le xs.length xs.length (TypedReverse.row xs) s t target ∧
    Watched w le xs.length 0 s t 0 observed

def Sorted (xs : Column) (e : Element) (le : Bool) (observed : Nat) :=
  let w := receiver xs e
  let q := ((input true xs).sample e).request
  TypedSort.Opens .omitted (q.layout e .passthrough) (q.capacity e) ∧
  ∃ ys s t, TypedColumn.Built true xs ys e .passthrough le s ∧
    TypedSort.Completes w le .omitted ys (task xs e).expected s t (.normal target) ∧
    linear 0 (task xs e).expected.length (linear 0 ys.length 0) = observed ∧
    Compared e observed 3

def Done (xs : Column) (e : Element) (le : Bool) (observed : Nat) : Area → Prop
  | .reverse => Reversed xs e le observed
  | .sort => Sorted xs e le observed

theorem run {op : Area} {xs : Column} {e : Element} (ok : accepted xs e op = true)
    (flags : Features) (le : Bool) : Done xs e le 0 op := by
  have selected : Factory.passthrough ∈ TypedCtorNew.options true {flags with immutable:=false} :=
    .head _
  cases op with
  | reverse =>
    rw [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨made,exact,small⟩ := ok
    obtain ⟨s,created⟩ := built made exact (fun _ => rfl) selected le
    have values := TypedReverse.initialized (fun _ h => by cases h) rfl created.writes
    have bound := TypedArraySetup.in_bounds (Bool.and_eq_true_iff.mp made).1 .passthrough
    have names : TypedSwaps.Named xs.length := fun _ h =>
      TypedIndices.bounded (Nat.lt_of_lt_of_le h small)
    obtain ⟨t,reversed⟩ := TypedSwaps.execute (Nat.le_refl _) created.size names values
    exact ⟨TypedReverse.opened rfl bound,s,t,created,reversed,silent reversed.run 0⟩
  | sort =>
    rw [accepted] at ok
    obtain ⟨inherited,_,ys,s,t,source,sorted,_⟩ := TypedSort.invoke ok (fun _ => rfl) selected le
    have order := sorted.identity.2
    refine ⟨inherited .omitted,ys,s,t,source,sorted,?_,compared _ _⟩
    rw [noReads order.returned.names,noReads order.earlier.names]
end JsProof.Test262.TypedInPlaceLength
