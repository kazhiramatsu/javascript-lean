import Test262TypedArrayIndexRead
import Test262ByteConversions

/-! Sequential construction of a dense, in-range typed array whose
primitive initializers survive their conversion. Every read is derived
from byte writes. Later elements cannot change earlier ones. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects TypedArrays DataViews
open ByteConversions (Column atIndex)
open Values (Datum)

def converted (kind : Element) (v : Datum) : Objects.Value :=
  match kind,v with
  | .clamped,.number n => ByteConversions.input .clamped n
  | _,_ => .primitive v

def exactCell (kind : Element) (v : Datum) :=
  ByteConversions.compare (TypedArrayResize.format kind) (converted kind v) v

def region (w : Witness) (little : Bool) (i : Nat) :=
  (Snapshot.mk w little zeros).span i

theorem successive (w : Witness) (little : Bool) (i : Nat) :
    (region w little i).start + (region w little i).width = (region w little (i+1)).start := by
  change w.view.offset + i*w.view.element.bytes + w.view.element.bytes =
    w.view.offset + (i+1)*w.view.element.bytes
  rw [Nat.succ_mul,Nat.add_assoc]

inductive Filled (w : Witness) (little : Bool) :
    Nat → Column → Bytes → Bytes → Prop where
  | nil : Filled w little i [] h h
  | cons : (TypedArrayResize.format w.view.element).encode (converted w.view.element x) =
      some (word,nan) → (TypedArrayResize.format w.view.element).decode word = .primitive x →
      Stores (region w little i) word h k → Filled w little (i+1) tail k last →
      Filled w little i (x :: tail) h last

variable {w : Witness} {little : Bool} {i : Nat} {xs : Column} {h last : Bytes}

theorem fill (ok : xs.all (exactCell w.view.element) = true) (little : Bool) (i : Nat)
    (h : Bytes) : ∃ final, Filled w little i xs h final := by
  induction xs generalizing i h with
  | nil => exact ⟨_,.nil⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨word,nan,encoded,decoded⟩ := ByteConversions.compare_iff.mp ok.1
    obtain ⟨final,rest⟩ := ih ok.2 (i+1) ((region w little i).write word h)
    exact ⟨final,.cons encoded decoded ((region w little i).stores word h) rest⟩

theorem Filled.earlier (done : Filled w little i xs h last) (j : Nat)
    (before : j < (region w little i).start) :
    last w.view.buffer j = h w.view.buffer j := by
  induction done with
  | nil => rfl
  | @cons _ _ _ i _ _ _ _ _ _ write _ ih =>
    have below : j < (region w little (i+1)).start := by
      rw [← successive]
      exact Nat.lt_of_lt_of_le before (Nat.le_add_right _ _)
    exact (ih below).trans (write.outside _ _ (.inr (.inl before)))

theorem Filled.read (done : Filled w little i xs h last) {j : Nat} {x : Datum}
    (present : atIndex xs j = some x) :
    (Snapshot.mk w little last).value (i+j) = .primitive x := by
  induction done generalizing j with
  | nil => cases present
  | @cons value word nan i h k tail last encoded decoded write rest ih =>
    cases j with
    | zero =>
      cases present
      have kept : (region w little i).read last = (region w little i).read k := by
        apply pack_congr
        intro m inside
        apply rest.earlier
        rw [← successive]
        exact Nat.add_lt_add_left inside _
      have fits : word < 256^(region w little i).width := by
        change word < 256^w.view.element.bytes
        rw [← (TypedArrayResize.codec _).1]
        exact (Format.encoded encoded).1
      change (TypedArrayResize.format w.view.element).decode
        ((region w little i).read last) = _
      rw [kept,write.recovered,Nat.mod_eq_of_lt fits,decoded]
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih present

end JsProof.Test262.TypedArrayIndex
