import Test262TypedWindowShape

/-!
Source bytes, a disjoint fresh block and exact shifted reads for both
methods. Preserve arbitrary byte order and the source representation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)


open TypedArrays.Window (clone Copied aliased)
open TypedSetCopy (Contents)

def rebase (mem : Bytes) : Bytes := fun b =>
  if b = sourceBuffer then mem bufferId else if b = outputBuffer then fun _ => 0 else mem b

def post (w : Witness) (cut : Span) (mem : Bytes) : Method → Bytes
  | .slice => clone w (output w cut .slice) cut mem
  | .subarray => mem

variable {a : Input} {e : Element} {f : Factory} {cut : Span}
  {mem : Bytes} {le : Bool} {i : Nat} {m : Method} {xs ys : Column} {d : Datum}

theorem copied (a : Input) (e : Element) (f : Factory) (cut : Span) (mem : Bytes) :
    Copied (original a e f) (output (original a e f) cut .slice) cut mem
      (post (original a e f) cut mem .slice) :=
  ⟨(by decide : sourceBuffer ≠ outputBuffer),rfl,rfl⟩

theorem stable (a : Input) (e : Element) (f : Factory) (cut : Span) (mem : Bytes)
    (m : Method) (i : Nat) :
    post (original a e f) cut (rebase mem) m sourceBuffer i = mem bufferId i := by
  cases m with
  | slice => exact (copied a e f cut (rebase mem)).preserves _
  | subarray => rfl

theorem shifted (a : Input) (e : Element) (f : Factory) (le : Bool) (mem : Bytes)
    (m : Method) (hit : i < cut.count) :
    (Snapshot.mk (output (original a e f) cut m) le
      (post (original a e f) cut (rebase mem) m)).value i =
      (a.sample.snapshot e f le mem).value (cut.first + i) := by
  cases m with
  | slice =>
    exact congrArg (format e).decode ((copied a e f cut (rebase mem)).bits hit le)
  | subarray =>
    exact congrArg (format e).decode (aliased cut (original a e f) resultId le i (rebase mem))

def compare (xs : Column) : Nat → Column → Bool
  | _,[] => true
  | i,x::ys => decide (atIndex xs i = some x) && compare xs (i+1) ys

theorem seen {j : Nat} (ok : compare xs i ys = true) (hit : atIndex ys j = some d) :
    atIndex xs (i+j) = some d := by
  induction ys generalizing i j with
  | nil => cases hit
  | cons _ _ ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => cases hit;exact of_decide_eq_true first
    | succ j =>
      have found := ih tail hit
      rw [Nat.add_assoc,Nat.add_comm 1] at found
      exact found

theorem contents (ready : TypedArrayIndex.Prepared a.sample e f le mem)
    (size : cut.count = ys.length) (ok : compare a.cells cut.first ys = true) :
    Contents (output (original a e f) cut m) le (post (original a e f) cut (rebase mem) m) ys := by
  intro i d hit
  have inside := TypedArrayIndex.in_range.mp ⟨_,hit⟩
  rw [← size] at inside
  rw [shifted a e f le mem m inside]
  exact ready.liveValue rfl _ (seen ok hit)
end JsProof.Test262.TypedWindow
