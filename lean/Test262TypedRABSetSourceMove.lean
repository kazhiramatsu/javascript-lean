import Test262TypedRABSetSourceAcquire
import Test262TypedRABSetSourceDense

/-!
The same observable packet applies to both families, but the proof
retains which abstract method ran. On a bad view, only the Number
route reaches TypedArray.prototype.set. No byte of the source block
is changed by a successful copy.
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
open TypedRABBatch (validate)

def move (r : Region) (s : Buffer) (xs : Row) (x : Option Nat) (fails : Bool) : Option Row :=
  if toIndex x ≤ 10 then
    match r.length s.size with
    | none => if fails then some xs else none
    | some n =>
      if fails then none
      else if below (column r s) n && decide (toIndex x+n ≤ xs.length) then
        some (replace xs (values (column r s) n) (toIndex x))
      else none
  else none

inductive Transfer (fixed : Bool) (r : Region) (e d : Element) (le : Bool)
    (b : Block) (x : Option Nat) (xs : Row) (h : Bytes) : Bool → Bytes → Prop where
  | sourceError : big d = false →
      Refused (r.record e b) (dst fixed d) x (combine b.data h) → Transfer fixed r e d le b x xs h true h
  | iteratorError : big d = true → validate r e b = .typeError → Transfer fixed r e d le b x xs h true h
  | typed : big d = false →
      Called (r.record e b) (dst fixed d) le x xs ys (combine b.data h) t →
      (∀ i, t 0 i = b.data 0 i) → Transfer fixed r e d le b x xs h false t
  | ordinary : big d = true →
      Acquired r e le b ys → Dense.Done (dst fixed d) le x ys (combine b.data h) t →
      (∀ i, t 0 i = b.data 0 i) → Transfer fixed r e d le b x xs h false t

variable {e d : Element} {s : Buffer} {r : Region} {fixed le : Bool}
  {b : Block} {h : Bytes} {xs ys : Row} {x : Option Nat} {n : Nat}

theorem succeeded (image : Image e le s b) (same : big e = big d)
    (before : Target fixed d le xs h) (valid : r.length s.size = some n)
    (small : below (column r s) n = true) (room : toIndex x+n ≤ xs.length) :
    ∃ t, Transfer fixed r e d le b x xs h false t ∧
      Target fixed d le (replace xs (values (column r s) n) (toIndex x)) t := by
  cases family : big d with
  | false =>
    obtain ⟨t,done,last,stable⟩ := copied image same before valid small room
    exact ⟨t,.typed family done stable,last⟩
  | true =>
    have trace := acquired image valid (same.trans family) family
    have read := source (h:=h) image same valid small
    have fit : toIndex x + (entries d (values (column r s) n)).length ≤ 6 := by
      rw [width,packet_length,← before.count]
      exact room
    obtain ⟨t,done⟩ := Dense.done (w:=dst fixed d)
      (show owner+1 ≠ 0 from Nat.succ_ne_zero _) (length fixed d) (by decide)
      fit read.exact le (combine b.data h)
    exact ⟨t,.ordinary family trace done (done.other (show 0 ≠ 1 by decide)),
      before.next (done.retained (before.combine b.data).contents)⟩

theorem moved {fails : Bool} (image : Image e le s b) (same : big e = big d)
    (before : Target fixed d le xs h) (ok : move r s xs x fails = some ys) :
    ∃ t, Transfer fixed r e d le b x xs h fails t ∧ Target fixed d le ys t := by
  rw [move] at ok
  by_cases shift : toIndex x ≤ 10
  · rw [ite_eq_left shift] at ok
    cases valid : r.length s.size with
    | none =>
      rw [valid] at ok
      cases fails with
      | false => cases ok
      | true =>
        cases ok
        cases family : big d with
        | false => exact ⟨h,.sourceError family (refused image valid shift fixed d h),before⟩
        | true => exact ⟨h,.iteratorError family (TypedRABBatch.rejected image valid),before⟩
    | some n =>
      rw [valid] at ok
      cases fails with
      | true => cases ok
      | false =>
        change (if below (column r s) n && decide (toIndex x+n ≤ xs.length) then
          some (replace xs (values (column r s) n) (toIndex x)) else none) = some ys at ok
        split at ok
        · next proceed =>
          cases ok
          obtain ⟨small,room⟩ := Bool.and_eq_true_iff.mp proceed
          exact succeeded image same before valid small (of_decide_eq_true room)
        · cases ok
  rw [ite_eq_right shift] at ok;cases ok
end JsProof.Test262.TypedRABSetSource
