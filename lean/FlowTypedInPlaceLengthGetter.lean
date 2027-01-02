import Test262TypedInPlaceLength
import FlowTypedRangeReturnShadow
import FlowTypedSetStoreHistory
import FlowTypedSwapComplete

/-! The three descriptor writes preserve the method. Explicit reads
by the comparison helper advance the counter after the assertion. -/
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
open TypedSetSlotsComposition (put put_iff)
open TypedSetStoreComposition (assertResult assert_iff)

def Staged (area : TypedInPlaceLength.Area) (e : Element) :=
  (∃ next, Trace (put lengthKey (Shadow.counted.fields 2)) parent () next ∧
    Preserved area parent next) ∧
  (∃ next, Trace (put lengthKey (Shadow.counted.fields 1)) (concrete e) () next ∧
    Preserved area (concrete e) next) ∧
  TypedRangeReturnComposition.Installed e .counted false ∧
  Preserved area (ownBase e) (installed e .counted false)

theorem staged_iff : Staged area e ↔ Installed area e := by
  constructor
  · rintro ⟨⟨a,u,v⟩,⟨b,w,x⟩,g,f⟩
    exact ⟨⟨a,put_iff.mp u,v⟩,⟨b,put_iff.mp w,x⟩,
      TypedRangeReturnComposition.installed_iff.mp g,f⟩
  · rintro ⟨⟨a,u,v⟩,⟨b,w,x⟩,g,f⟩
    exact ⟨⟨a,put_iff.mpr u,v⟩,⟨b,put_iff.mpr w,x⟩,
      TypedRangeReturnComposition.installed_iff.mpr g,f⟩

def read := assertResult (TypedIntrinsic.read Shadow.counted.get 0 lengthKey 1)
  (.normal (num 0))

theorem read_iff : Trace read (current e n) () (current e (n+1)) ↔ Reads e n :=
  assert_iff.trans TypedIntrinsic.trace_iff

def compare := Flow.Series.compile (fun _ : Unit => read) [(),(),()]

theorem count (e : Element) (n : Nat) :
    Trace compare (current e n) () (current e (n+3)) := by
  have one (i : Nat) := Flow.VM.execution_iff.mp (read_iff.mpr (reads e i))
  exact Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr ⟨_,one n,Flow.Series.cons.mpr
    ⟨_,one (n+1),Flow.Series.cons.mpr ⟨_,one (n+2),.done⟩⟩⟩)

theorem compared_iff : Trace compare (current e a) () (current e b) ↔ Compared e a b := by
  constructor
  · intro h
    have eq := ((Flow.Runs.deterministic (Flow.VM.execution_iff.mp h)
      (Flow.VM.execution_iff.mp (count e a))).2)
    have hits : b = a+3 := congrArg Objects.Heap.extra eq
    cases hits
    exact compared e a
  · intro old; rw [old.count]; exact count e a

end JsProof.Test262.TypedInPlaceLengthComposition
