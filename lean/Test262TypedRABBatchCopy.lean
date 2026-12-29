import Test262TypedRABBatchSyntax
import ObjectTypedRangeAlias
import Test262TypedRABCopyMemory

/-!
The same transfer proof works at any aligned view offset. The
current byte image may have a different length from the initial one.
The source and destination are stable during each primitive call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open TypedArrays.Window (Span)
open TypedArrays.Ranges (copy live original translate Changed copy_placed copied_at)
open TypedRABCopy (tracking read_word)
open ArrayRange (Copy)

def window (r : Region) : Span := ⟨r.offset,r.endPos,r.count.isNone⟩

theorem exact_window (r : Region) (e : Element) :
    (window r).view (tracking.view e) = r.view e := by
  have start : (window r).offset (tracking.view e) = r.offset*e.bytes := by
    change 0*e.bytes + r.offset*e.bytes = _
    rw [Nat.zero_mul,Nat.zero_add]
  have fixed : (window r).fixed = r.count := by
    rcases r with ⟨first,_|k⟩
    · rfl
    · change some (first+k-first) = _
      rw [Nat.add_sub_cancel_left]
  rw [Span.view,start,fixed]
  rfl

def moved (r : Region) (s : Buffer) (c : Copy) (n : Nat) : Buffer :=
  ⟨s.size,fun i => s.cell (original (translate r.offset c) (live c n) i)⟩

def backing (r : Region) (b : Block) (e : Element) (c : Copy) (n : Nat) :=
  {b with data:=copy (r.view e) c n b.data}

variable {s : Buffer} {r : Region} {e : Element} {le : Bool}
  {b : Block} {n i : Nat} {c : Copy}

theorem from_slot (fits : r.length s.size = some n) (inside : i < s.size) :
    original (translate r.offset c) (live c n) i < s.size := by
  unfold original
  split
  · next hit =>
    have within : i-(translate r.offset c).target < live c n := by
      exact Nat.lt_of_add_lt_add_left (by rw [Nat.add_sub_of_le hit.1];exact hit.2)
    have source := (TypedArrays.Ranges.live_bounds within).1
    rw [translate]
    dsimp only
    rw [Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left source r.offset) (IteratorResize.room fits)
  · exact inside

structure Transferred (r : Region) (b : Block) (e : Element) (c : Copy) (n : Nat) : Prop where
  changed : Changed (r.view e) c b.data (live c n) (backing r b e c n).data
  es25 : TypedArrays.Ranges.copy25 (r.view e) c n b.data = (backing r b e c n).data
  es26 : TypedArrays.Ranges.copy26 (r.view e) c n b.data = (backing r b e c n).data

theorem transferred (r : Region) (b : Block) (e : Element) (ok : live c n = c.count) :
    Transferred r b e c n := by
  have same := TypedArrays.Ranges.stable_transfer ok (r.view e) b.data
  exact ⟨copy_placed _ _ _ _,same.1,same.2⟩

theorem copied (image : Image e le s b) (fits : r.length s.size = some n) (c : Copy) :
    Image e le (moved r s c n) (backing r b e c n) := by
  refine ⟨image.bound,image.size,image.max,?_⟩
  intro i inside
  refine Eq.trans ?_ (image.atIndex _ (from_slot (c:=c) fits (i:=i) inside))
  rw [read_word,read_word e le b]
  have placed := copied_at (window r) (tracking.view e) c n b.data le i
  rw [exact_window] at placed
  exact congrArg (format e).decode placed
end JsProof.Test262.TypedRABBatch
