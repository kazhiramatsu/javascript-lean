import Test262IteratorStableWrites
import Test262TypedSpan
import Test262TypedArrayWriteSet

/-!
Typed [[Set]] on an arbitrary fixed or tracking view after a resize.
Both in-bounds and invalid writes go through primitive conversion on the
same receiver. Live writes use the exact offset in the whole byte image.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent span written Fill)
open IteratorResizeCallback (cells)
open KeyedTable.Read (take text Reader)
open IteratorResize.Read (nat width loop)
open IteratorResizeCallback.Read (items compare)
open Assign (lengthKey indexKey)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion)
open DataViews (Bytes zeros)
open TypedArrays (SetRead)
open ForOf.Resize (load)
open TypedArrayIndex (Snapshot)

def layout (r : Region) (e : Element) (le : Bool) : TypedArrayWrite.Layout :=
  ⟨owner,r.view e,le⟩

def memory {S : Type} (b : Block) (h : Heap S) : TypedArrayWrite.State S :=
  ⟨.live b.size,b.data,h⟩

def snap (r : Region) (e : Element) (le : Bool) (b : Block) : Snapshot :=
  ⟨r.record e b,le,b.data⟩

def Stored (r : Region) (e : Element) (le : Bool) (i : Nat) (x : Datum)
    (b t : Block) : Prop :=
  t.size = b.size ∧ t.maximum = b.maximum ∧
  ∀ {S : Type} (hook : TypedArrayWrite.Primitive S) call h,
    TypedArrayWrite.setIndexed hook call (layout r e le) (memory b h)
      (indexKey i) (.primitive x) (.object owner) =
      some (.normal true,memory t h)

def write (r : Region) (i n : Nat) (s : Buffer) :=
  if i < cells r s then setCell s (r.offset+i) n else s

theorem address (r : Region) (e : Element) (le : Bool) (b : Block) (i : Nat) :
    (snap r e le b).span i = (span e 0).span le (r.offset+i) := by
  change DataViews.Span.mk 0 (r.offset*e.bytes+i*e.bytes) e.bytes le = _
  rw [← Nat.add_mul];rfl

variable {r : Region} {e : Element} {le : Bool} {i n : Nat} {x d : Datum}
  {b : Block} {s : Buffer}

theorem ignored (image : Image e le s b) (small : i < 10)
    (miss : ¬i < cells r s)
    (cast : TypedArrayWrite.scalar (TypedArrayWrite.isBig e) x = some (.normal d)) :
    Stored r e le i x b b := by
  refine ⟨rfl,rfl,?_⟩
  intro S hook call h
  have absent := TypedSpan.absent (a:=snap r e le b) small
    (by change ¬i < (r.record e b).length.getD 0
        rw [IteratorResizeCallback.length_read image];exact miss)
  exact TypedArrayWrite.indexed_iff.mpr ⟨_,(TypedSearch.key_proof small).canonical,
    .same rfl (.done (.scalar rfl cast) (.invalid (TypedArrayIndex.absent_iff.mp absent)))⟩

theorem available (live : i < cells r s) (image : Image e le s b) (small : i < 10) :
    TypedArrayIndex.Valid (r.record e b) (.ofNat i) i := by
  rw [← IteratorResizeCallback.length_read image] at live
  cases z : (r.record e b).length with
  | none =>
    rw [z] at live
    exact False.elim (Nat.not_lt_zero i live)
  | some count =>
    rw [z] at live
    exact (TypedSearch.key_proof small).valid _ count z live

def commit (r : Region) (e : Element) (le : Bool) (i word : Nat) (b : Block) : Block :=
  {b with data:=((span e 0).span le (r.offset+i)).write word b.data}

theorem stored {word : Nat} {nan : Bool} (image : Image e le s b)
    (small : i < 10) (live : i < cells r s)
    (cast : TypedArrayWrite.scalar (TypedArrayWrite.isBig e) x = some (.normal (scalar e n)))
    (enc : (format e).encode (conversion e n) = some (word,nan)) :
    Stored r e le i x b (commit r e le i word b) := by
  refine ⟨rfl,rfl,?_⟩
  intro S hook call h
  have bytes : memory (commit r e le i word b) h =
      TypedArrayWrite.write (layout r e le) (memory b h) i word := by
    unfold TypedArrayWrite.write
    change _ = TypedArrayWrite.State.mk _ (((snap r e le b).span i).write word b.data) h
    rw [address];rfl
  have code : TypedArrayWrite.encode (layout r e le) (scalar e n) =
      (format e).encode (conversion e n) := by cases e <;> rfl
  rw [bytes]
  exact TypedArrayWrite.indexed_iff.mpr ⟨_,(TypedSearch.key_proof small).canonical,
    .same rfl (.done (.scalar rfl cast) (.hit (available live image small) (code.trans enc)))⟩

theorem save (image : Image e le s b) (small : i < 10) (digit : n < 11)
    (cast : TypedArrayWrite.scalar (TypedArrayWrite.isBig e) x = some (.normal (scalar e n))) :
    ∃ t, Stored r e le i x b t ∧ Image e le (write r i n s) t := by
  unfold write
  by_cases live : i < cells r s
  · rw [ite_eq_left live]
    obtain ⟨word,nan,enc,dec⟩ := IteratorResize.small e digit
    have store := ((span e 0).span le (r.offset+i)).stores word b.data
    refine ⟨_,stored image small live cast enc,image.bound,image.size,image.max,?_⟩
    intro j valid
    change load _ _ _ _ = .primitive (scalar e (if j = r.offset+i then n else s.cell j))
    by_cases hit : j = r.offset+i
    · subst j
      rw [ite_eq_left rfl]
      have fit : word < 256^((span e 0).span le (r.offset+i)).width := by
        change word < 256^e.bytes
        rw [← (TypedArrayResize.codec e).1]
        exact (DataViews.Format.encoded enc).1
      exact (congrArg (format e).decode (store.recovered.trans (Nat.mod_eq_of_lt fit))).trans dec
    · rw [ite_eq_right hit,← image.atIndex j valid]
      exact congrArg (format e).decode (store.framed (ForOf.Typed.apart (span e 0) le (Ne.symm hit)))
  · rw [ite_eq_right live]
    exact ⟨b,ignored image small live cast,image⟩
end JsProof.Test262.TypedSetResize
