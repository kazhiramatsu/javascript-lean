import Test262TypedSpeciesCountRead

/-!
Sequential typed stores can replace an initial segment while retaining
an existing suffix. The proof reads each final value from the byte image
and applies to both byte orders and every supported element width.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesIdentity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)
open TypedSpeciesCount (Operation Body Applied image computed collected Collected Created
  callArgs map_length blank Copied copyWindow copied)
open TypedArrayIndex (Filled exactCell)
open TypedSpeciesRegionArgs (sliced sliced_length)

open DataViews (pack)

def Observed (w : Witness) (le : Bool) (mem : Bytes) (xs : Column) :=
  w.length = some xs.length ∧ ∀ i x, atIndex xs i = some x →
    (Snapshot.mk w le mem).value i = .primitive x

def replace (xs previous : Column) : Column := xs ++ previous.drop xs.length

theorem size {xs previous : Column} (fits : xs.length ≤ previous.length) :
    (replace xs previous).length = previous.length := by
  rw [replace,List.length_append,List.length_drop,Nat.add_sub_of_le fits]

theorem drop_index {xs : Column} {n j x} (found : atIndex (xs.drop n) j = some x) :
    atIndex xs (n+j) = some x := by
  induction n generalizing xs with
  | zero => rw [Nat.zero_add];exact found
  | succ n ih =>
    cases xs with
    | nil => cases found
    | cons a rest =>
      rw [Nat.succ_add]
      exact ih (xs:=rest) found

theorem slot {xs previous : Column} {i x} (found : atIndex (replace xs previous) i = some x) :
    atIndex xs i = some x ∨ (xs.length ≤ i ∧ atIndex previous i = some x) := by
  induction xs generalizing previous i with
  | nil => exact .inr ⟨Nat.zero_le _,found⟩
  | cons y ys ih =>
    cases i with
    | zero => exact .inl found
    | succ i =>
      have tail : atIndex (replace ys (previous.drop 1)) i = some x := by
        change atIndex (ys ++ previous.drop (ys.length+1)) i = some x at found
        rw [replace,List.drop_drop,Nat.add_comm]
        exact found
      rcases ih tail with here|⟨after,there⟩
      · exact .inl here
      · refine .inr ⟨Nat.succ_le_succ after,?_⟩
        rw [Nat.add_comm]
        exact drop_index there

variable {w : Witness} {le : Bool} {xs previous : Column} {start : Nat} {mem prior final : Bytes}

theorem after (writes : Filled w le start xs mem final) {j : Nat}
    (later : start + xs.length ≤ j) :
    (Snapshot.mk w le final).value j = (Snapshot.mk w le mem).value j := by
  induction writes with
  | nil => rfl
  | @cons x word nan i h t tail last encoded decoded put rest ih =>
    have leaves : (i+1) + tail.length ≤ j := by
      rw [Nat.add_assoc,Nat.add_comm 1 tail.length]
      exact later
    rw [ih leaves]
    have greater : i+1 ≤ j := Nat.le_trans (Nat.le_add_right _ _) leaves
    have aligned : (TypedArrayIndex.region w le i).start +
        (TypedArrayIndex.region w le i).width ≤ (TypedArrayIndex.region w le j).start := by
      rw [TypedArrayIndex.successive]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ greater) _
    apply congrArg (TypedArrayResize.format w.view.element).decode
    exact put.framed (.inr (.inl aligned))

theorem contents (writes : Filled w le 0 xs mem final)
    (len : w.length = some xs.length) : Observed w le final xs := by
  refine ⟨len,?_⟩
  intro i x found
  have got := writes.read found
  rw [Nat.zero_add] at got
  exact got

theorem replaced (first : Filled w le 0 previous mem prior)
    (second : Filled w le 0 xs prior final)
    (len : w.length = some previous.length) (fits : xs.length ≤ previous.length) :
    Observed w le final (replace xs previous) := by
  refine ⟨by rw [size fits,len],?_⟩
  intro i x found
  rcases slot found with here|⟨later,there⟩
  · have got := second.read here
    rw [Nat.zero_add] at got
    exact got
  · rw [after second (by rw [Nat.zero_add]; exact later)]
    exact (contents first len).2 i x there

theorem packed {src dst : Nat → UInt8} {left right width : Nat} (le : Bool)
    (same : ∀ i, i < width → src (left+i) = dst (right+i)) :
    pack src le left width = pack dst le right width := by
  induction width generalizing left right with
  | zero => rfl
  | succ n ih =>
    have head : src left = dst right := same 0 (Nat.succ_pos _)
    have tail : pack src le (left+1) n = pack dst le (right+1) n := by
      apply ih
      intro i hit
      rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm 1 i]
      exact same _ (Nat.succ_lt_succ hit)
    rw [pack,pack,head,tail]
end JsProof.Test262.TypedSpeciesIdentity
