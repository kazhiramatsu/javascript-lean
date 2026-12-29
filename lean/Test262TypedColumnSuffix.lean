import Test262TypedColumnWrites

/-! A prefix of contiguous writes preserves the suffix byte by byte, including when
the next element conversion throws. No assumptions on the chosen NaN payload. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedColumn
open Objects TypedArrays DataViews
open ByteConversions (Column)
open TypedArrayIndex (Snapshot region successive)

variable {w : Witness} {le : Bool} {i : Nat} {xs ys : Column} {start last : History}

theorem blank (w : Witness) (le : Bool) (j : Nat) (pick : Encoding) :
    (Snapshot.mk w le (replay pick [])).value j = TypedArrayResize.zeroValue w.view.element := by
  change (TypedArrayResize.format w.view.element).decode
    (pack (zeros w.view.buffer) le (region w le j).start w.view.element.bytes) = _
  rw [pack_zero (bytes:=zeros) (buffer:=w.view.buffer) (fun _ => rfl)]
  exact (TypedArrayResize.codec w.view.element).2.1

theorem monotone_region (w : Witness) (le : Bool) {i j : Nat} (h : i ≤ j) :
    (region w le i).start ≤ (region w le j).start :=
  Nat.add_le_add_left (Nat.mul_le_mul_right w.view.element.bytes h) _

theorem Writes.later (done : Writes w le i xs ys start last) (pick : Encoding)
    {id pos : Nat} (after : (region w le (i + xs.length)).start ≤ pos) :
    replay pick last id pos = replay pick start id pos := by
  induction done with
  | nil => rfl
  | @cons x d n flag y i xs ys start last _ enc dec rest ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at after
    have right : (region w le i).start + (region w le i).width ≤ pos := by
      rw [successive]
      exact Nat.le_trans (monotone_region w le (Nat.le_add_right _ xs.length)) after
    exact (ih after).trans ((recorded pick start (update w le i n flag)).outside
      id pos (.inr (.inr right)))

theorem Writes.unwritten (done : Writes w le i xs ys start last) (pick : Encoding)
    {j : Nat} (after : i + xs.length ≤ j) :
    (Snapshot.mk w le (replay pick last)).value j =
      (Snapshot.mk w le (replay pick start)).value j := by
  have same : (region w le j).read (replay pick last) = (region w le j).read (replay pick start) := by
    apply pack_congr
    intro m _
    exact done.later pick (Nat.le_trans (monotone_region w le after) (Nat.le_add_right _ m))
  change (TypedArrayResize.format w.view.element).decode ((region w le j).read _) =
    (TypedArrayResize.format w.view.element).decode ((region w le j).read _)
  rw [same]

end JsProof.Test262.TypedColumn
