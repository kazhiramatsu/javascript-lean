import Test262TypedRABSetSourceTarget

/-!
The Number branch calls set on the actual typed source. Preserve
omission versus an explicit zero, take the lengths of both views,
then select the same-kind byte copy or an exact per-value conversion.
A source now out of bounds is still a typed source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABOrigin (Cells Sampled Compared values column below)

open TypedArrays.Transfer (scalarOffset Runs rawOps remote Present offset_normal target_live bad_source)
open TypedSetCopy (slots load Pair)
open TypedSetTables (Transferred)

def offset : Option Nat → V
  | none => .primitive .undef
  | some i => .primitive (.number (.ofNat i))

def toIndex (x : Option Nat) := x.getD 0

def numeric : Option Nat → Number
  | none => .nan
  | some i => .ofNat i

theorem argument (x : Option Nat) : scalarOffset (offset x) = some (numeric x) := by
  cases x <;> rfl

theorem index {x : Option Nat} (ok : toIndex x ≤ 10) :
    ArraySearch.truncate (numeric x) = .natural (toIndex x) := by
  cases x with
  | none => rfl
  | some i => exact ArraySearch.trunc_nat (Nat.le_trans ok (by decide))

variable {e d : Element} {le fixed : Bool} {r : Region} {s : Buffer} {b : Block}
  {h t : Bytes} {x : Option Nat} {n : Nat} {xs : Row}

structure Slice (a : Witness) (d : Element) (le : Bool) (h : Bytes) (ys : Row) : Prop where
  size : a.length = some (entries d ys).length
  exact : (entries d ys).all (exactCell d) = true
  read : Contents a le h (entries d ys)

theorem source (image : Image e le s b) (same : big e = big d)
    (valid : r.length s.size = some n) (small : below (column r s) n = true) :
    Slice (r.record e b) d le (combine b.data h) (values (column r s) n) := by
  have reads := TypedRABOrigin.sampled image valid small
  refine ⟨by rw [width,packet_length,IteratorResize.measured image,valid],exact_row d ?_,contents ?_⟩
  · intro i live
    rw [packet_length] at live
    rw [packet_cell _ live]
    exact TypedRABOrigin.bounded small live
  · intro i live
    rw [packet_length] at live
    rw [packet_cell _ live,← TypedRABOrigin.same_scalar same]
    exact (reads i (Nat.zero_le _) (by rw [Nat.zero_add];exact live)).2

def Called (a target : Witness) (le : Bool) (x : Option Nat) (xs ys : Row) (h t : Bytes) :=
  Transferred a target le (offset x) (toIndex x)
    (entries target.view.element xs) (entries target.view.element ys) h t

theorem copied (image : Image e le s b) (same : big e = big d)
    (before : Target fixed d le xs h) (valid : r.length s.size = some n)
    (small : below (column r s) n = true) (room : toIndex x+n ≤ xs.length) :
    ∃ t, Called (r.record e b) (dst fixed d) le x xs (values (column r s) n)
      (combine b.data h) t ∧ Target fixed d le (replace xs (values (column r s) n) (toIndex x)) t ∧
      ∀ i, t 0 i = b.data 0 i := by
  have read := source (h:=h) image same valid small
  have views := TypedSetCopy.pair (a:=r.record e b) (b:=dst fixed d)
    (show owner ≠ owner+1 from Nat.ne_of_lt (Nat.lt_succ_self _))
    (fun eq => False.elim ((show 0 ≠ 1 by decide) eq)) read.size before.size
  have fit : toIndex x + (entries d (values (column r s) n)).length ≤ (entries d xs).length := by
    rw [width,width,packet_length];exact room
  have shift : toIndex x ≤ 10 := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans room (Nat.le_trans (Nat.le_of_eq before.count) (by decide)))
  obtain ⟨t,run⟩ := TypedSetTables.transferred views same fit (argument x)
    (index shift) read.exact read.read
  exact ⟨t,run,before.next (run.read (before.combine b.data).contents read.read),
    fun i => run.other (show 0 ≠ 1 by decide) i⟩

def Refused (a target : Witness) (x : Option Nat) (h : Bytes) :=
  Runs (remote a target (offset x)) (rawOps (slots a target) (load a target))
    ⟨[],h⟩ .start ⟨.source,.typeError,⟨[],h⟩⟩

theorem refused (image : Image e le s b) (invalid : r.length s.size = none)
    (ok : toIndex x ≤ 10) (fixed : Bool) (d : Element) (h : Bytes) :
    Refused (r.record e b) (dst fixed d) x (combine b.data h) := by
  let a := r.record e b
  let z := dst fixed d
  have present : Present (slots a z) (load a z) z 6 :=
    ⟨ite_eq_left rfl,ite_eq_left rfl,length fixed d⟩
  have slot : slots a z a.id = some a.view := by
    rw [slots,ite_eq_right (show a.id ≠ z.id from Nat.ne_of_lt (Nat.lt_succ_self _)),ite_eq_left rfl]
  have current : load a z a.view.buffer = a.capacity := by
    rw [load,ite_eq_right (show a.view.buffer ≠ z.view.buffer from (show 0 ≠ 1 by decide)),ite_eq_left rfl]
  have fail : TypedArrays.Transfer.inspect (slots a z) (load a z) a.id = none := by
    rw [TypedArrays.Transfer.inspect,slot]
    have size : (TypedArrays.witness (load a z) a.id a.view).length = none := by
      rw [TypedArrays.witness,current]
      exact (IteratorResize.measured image).trans invalid
    change (TypedArrays.witness _ _ _).length.bind _ = _
    rw [size];rfl
  apply offset_normal (d:=numeric x) present.object
    (show (rawOps (slots a z) (load a z)).toNumber ⟨[],combine b.data h⟩ (offset x) =
        some (.normal (numeric x),⟨[],combine b.data h⟩) from by
      change (scalarOffset (offset x)).map _ = _
      rw [argument];rfl)
  rw [index ok]
  refine .next (target_live present.inspect) (bad_source (src:=a.id) ?_ fail)
  change TypedArrays.Transfer.typed (TypedArrays.Transfer.branded (slots a z)) (.object a.id) = _
  rw [TypedArrays.Transfer.typed,TypedArrays.Transfer.branded,slot]
  rfl
end JsProof.Test262.TypedRABSetSource
