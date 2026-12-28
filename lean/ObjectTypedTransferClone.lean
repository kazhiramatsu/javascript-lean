import ObjectTypedTransferBytes

/-!
Word-level consequences of the equal-element copy loop. The raw
bytes, including any NaN payload and either zero sign, reach the
destination unchanged. This applies to overlapping views. The buffer
fields in these records are projected physical block identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Transfer
open Values

open DataViews (Bytes Span pack_congr)

def origin (v : View) : Octets := ⟨v.buffer,v.offset⟩
def position (v : View) (i : Nat) : Octets := ⟨v.buffer,v.offset+i*v.element.bytes⟩
def lane (v : View) (le : Bool) (i : Nat) : Span :=
  ⟨v.buffer,v.offset+i*v.element.bytes,v.element.bytes,le⟩

def rawCopy (a b : Witness) (start : Nat) (h : Bytes) :=
  octets (origin a.view) (position b.view start) h a.byteLength

structure Copied (a b : Witness) (start n m : Nat) (h t : Bytes) : Prop where
  same : a.view.element = b.view.element
  source : a.length = some n
  target : b.length = some m
  room : start+n ≤ m
  transfer : Moved (origin a.view) (position b.view start) h a.byteLength t

variable {a b : Witness} {start n m i : Nat} {h t : Bytes}

theorem copied (same : a.view.element = b.view.element)
    (source : a.length = some n) (target : b.length = some m) (room : start+n ≤ m)
    (h : Bytes) : Copied a b start n m h (rawCopy a b start h) :=
  ⟨same,source,target,room,moved ..⟩

theorem fits_length (source : a.length = some n) :
    ∃ cap, a.capacity = .live cap ∧ a.view.offset+n*a.view.element.bytes ≤ cap := by
  obtain ⟨id,v,cap⟩ := a
  cases cap with
  | detached => cases source
  | live cap =>
    have ok : (Witness.mk id v (.live cap)).outOfBounds = false := by
      cases hit : (Witness.mk id v (.live cap)).outOfBounds with
      | false => rfl
      | true => rw [(out_of_bounds hit).1] at source;cases source
    have bound := bytes_in_bounds (live_iff.mp ok) (i:=id)
    rw [Witness.byteLength,source] at bound
    exact ⟨cap,rfl,bound⟩

theorem Copied.extents (done : Copied a b start n m h t) :
    ∃ s d, a.capacity = .live s ∧ b.capacity = .live d ∧
      a.view.offset+a.byteLength ≤ s ∧ (position b.view start).start + a.byteLength ≤ d := by
  obtain ⟨s,src,high⟩ := fits_length done.source
  obtain ⟨d,dst,limit⟩ := fits_length done.target
  have len : a.byteLength = n*a.view.element.bytes := by rw [Witness.byteLength,done.source];rfl
  rw [len]
  refine ⟨s,d,src,dst,high,?_⟩
  change b.view.offset+start*b.view.element.bytes+n*a.view.element.bytes ≤ d
  rw [done.same,Nat.add_assoc,← Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ done.room) _) limit

theorem Copied.byte (done : Copied a b start n m h t) (within : i < a.byteLength) :
    t b.view.buffer ((position b.view start).start+i) = h a.view.buffer (a.view.offset+i) :=
  done.transfer.inside within

theorem Copied.lane (done : Copied a b start n m h t) (le : Bool) (within : i < n) :
    (Transfer.lane b.view le (start+i)).read t = (Transfer.lane a.view le i).read h := by
  have fit : i*a.view.element.bytes+a.view.element.bytes ≤ a.byteLength := by
    rw [Witness.byteLength,done.source,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ within
  have same := done.transfer.word le fit
  unfold Transfer.lane Span.read
  dsimp only
  rw [Nat.add_mul,← Nat.add_assoc,← done.same]
  unfold position origin at same
  dsimp only at same
  rw [← done.same] at same
  exact same

theorem Copied.stable (done : Copied a b start n m h t) (le : Bool)
    (outside : i < start ∨ start+n ≤ i) :
    (Transfer.lane b.view le i).read t = (Transfer.lane b.view le i).read h := by
  unfold Transfer.lane Span.read
  dsimp only
  apply pack_congr
  intro j inside
  apply done.transfer.outside
  right
  change b.view.offset + i*b.view.element.bytes + j < b.view.offset + start*b.view.element.bytes ∨
    b.view.offset + start*b.view.element.bytes + a.byteLength ≤ b.view.offset + i*b.view.element.bytes + j
  cases outside with
  | inl before =>
    left
    rw [Nat.add_assoc]
    apply Nat.add_lt_add_left
    have bound := Nat.mul_le_mul_right b.view.element.bytes before
    rw [Nat.succ_mul] at bound
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) bound
  | inr later =>
    right
    rw [Witness.byteLength,done.source,done.same]
    change b.view.offset + start*b.view.element.bytes + n*b.view.element.bytes ≤ _
    rw [Nat.add_assoc,← Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ later) _) (Nat.le_add_right _ _)

theorem Copied.separate (done : Copied a b start n m h t)
    {id : ObjectId} (different : id ≠ b.view.buffer) (pos : Nat) : t id pos = h id pos :=
  done.transfer.outside (.inl different)

end JsProof.Objects.TypedArrays.Transfer
