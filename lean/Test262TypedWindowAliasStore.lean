import Test262TypedWindow
import Test262TypedArrayWriteSet
import Test262TypedSetStore
import Test262TypedSetTablesNumeric

/-!
Single exact primitive writes through the typed-array [[Set]] route. The
observation lemma reads the updated element from concrete bytes and proves
preservation at every other element by disjointness of the byte spans.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Filled region)
open TypedSetCopy (Contents)
open TypedArrays.Window (Method Request Span Bound)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedWindow (output op rebase post)
open TypedArraySetup (factories tracks)

def allowed (e : Element) (x : Datum) : Bool :=
  TypedArrayIndex.exactCell e x &&
  match TypedArrayWrite.scalar (TypedArrayWrite.isBig e) x with
  | some (.normal d) => decide (d = x)
  | _ => false

variable {w : Witness} {e : Element} {x : Datum} {i n : Nat}
  {h t : Bytes} {le : Bool} {xs : Column}

theorem allow (ok : allowed e x = true) :
    TypedArrayIndex.exactCell e x = true ∧
    TypedArrayWrite.scalar (TypedArrayWrite.isBig e) x = some (.normal x) := by
  obtain ⟨encoded,same⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨encoded,?_⟩
  cases cast : TypedArrayWrite.scalar (TypedArrayWrite.isBig e) x with
  | none => rw [cast] at same;cases same
  | some r =>
    rw [cast] at same
    cases r with
    | normal d =>
      cases show d = x from of_decide_eq_true same
      rfl
    | _ => cases same

def Wrote (w : Witness) (le : Bool) (i : Nat) (x : Datum) (h t : Bytes) : Prop :=
  let a := Snapshot.mk w le h
  let b := Snapshot.mk w le t
  ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (call : Calls S) (heap : Heap S),
    TypedArrayWrite.setIndexed hook call (TypedArrayWrite.fromView a) (TypedArrayWrite.fromHeap a heap)
      (Assign.indexKey i) (.primitive x) (.object w.id) =
      some (.normal true,TypedArrayWrite.fromHeap b heap)

theorem write (ok : allowed w.view.element x = true)
    (size : w.length = some n) (hit : i < n) (small : i < 10) (le : Bool) (h : Bytes) :
    ∃ t, Wrote w le i x h t ∧ Filled w le i [x] h t := by
  obtain ⟨encoded,cast⟩ := allow ok
  obtain ⟨word,nan,enc,dec⟩ := ByteConversions.compare_iff.mp encoded
  let span := region w le i
  have key := TypedSearch.key_proof small
  refine ⟨span.write word h,?_,.cons enc dec (span.stores word h) .nil⟩
  intro S hook call heap
  apply TypedArrayWrite.indexed_iff.mpr
  exact ⟨_,key.canonical,.same rfl (.done (.scalar rfl cast)
    (.hit (key.valid w n size hit) enc))⟩

theorem updated (before : Contents w le h xs) (inside : i < xs.length)
    (set : Filled w le i [x] h t) : Contents w le t (xs.set i x) := by
  intro j y hit
  by_cases eq : j = i
  · cases eq
    rw [TypedSetStore.modified xs inside] at hit
    cases hit
    exact set.read (j:=0) rfl
  rw [TypedSetStore.retained xs eq] at hit
  refine Eq.trans ?_ (before j y hit)
  rcases Nat.lt_or_gt_of_ne eq with first | second
  · exact TypedSetTables.stored_before set first
  · exact TypedSetTables.stored_after set second
end JsProof.Test262.TypedWindowAlias
