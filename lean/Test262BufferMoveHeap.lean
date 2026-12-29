import Test262BufferMoveRead

/-!
Allocation and transfer use disjoint buffer identities 0 and 2. The corresponding
views use identities 1 and 3. Every source write and newly visible byte is accounted
for, independently of the agent's byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferMove
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Move


open DataViews

structure HeapImage where
  initial : Buffers.Slots
  before : Bytes
  result : Move.Result

def HeapImage.after (x : HeapImage) : Bytes :=
  copied 0 2 x.initial.size x.result.dest.size x.before

def HeapImage.target (x : HeapImage) :=
  live 2 x.result.dest.size x.result.dest.limit

def source (p : Program) := Buffers.Slots.create false p.size p.limit

def prepare (p : Program) : Option HeapImage :=
  match source p with
  | none => none
  | some b =>
    if (live 0 b.size b.limit).length = some p.contents.length then
      match paint 0 0 p.contents zeros with
      | none => none
      | some h =>
        match perform p.method p.length b with
        | none => none
        | some r => some ⟨b,h,r⟩
    else none

structure Formed (p : Program) (x : HeapImage) : Prop where
  alloc : source p = some x.initial
  range : (live 0 x.initial.size x.initial.limit).length = some p.contents.length
  written : paint 0 0 p.contents zeros = some x.before
  transfer : Performed p.method p.length x.initial x.result

theorem prepare_iff {p x} : prepare p = some x ↔ Formed p x := by
  constructor
  · intro yes
    rw [prepare] at yes
    split at yes
    · cases yes
    next b made =>
      split at yes
      next range =>
        split at yes
        · cases yes
        next h writes =>
          split at yes
          · cases yes
          next r transfer =>
            cases yes
            exact ⟨made,range,writes,performed_iff.mp transfer⟩
      · cases yes
  · rintro ⟨made,range,writes,transfer⟩
    simp only [prepare,made,range,writes,performed_iff.mpr transfer,ite_true]

theorem Formed.sizes {p x} (done : Formed p x) :
    x.initial.Valid ∧ x.initial.size = p.size ∧ x.initial.limit = p.limit ∧
    p.contents.length = p.size ∧ x.result.dest.size = p.length.getD p.size ∧
    x.result.dest.limit = p.method.keep p.limit ∧ x.result.dest.Valid := by
  obtain ⟨valid,len,cap,_⟩ := created done.alloc
  have view := done.range
  rw [live_length] at view
  refine ⟨valid,len,cap,(Option.some.inj view).symm.trans len,?_,?_,done.transfer.destination.2.1⟩
  · rw [done.transfer.destination.1,len]; rfl
  · rw [done.transfer.destination.1,cap]; rfl

theorem Formed.placed {p x} (done : Formed p x) (le : Bool) :
    Painted 0 le 0 p.contents zeros x.before ∧
    Copy 0 2 x.initial.size x.result.dest.size x.before x.after :=
  ⟨paint_sound done.written le,copy_bytes (by decide) _ _ _⟩

theorem Formed.byte {p x i v} (done : Formed p x) (le : Bool)
    (item : entry p.contents i = some v) (inside : i < x.result.dest.size) :
    ∃ word, Format.uint8.encode (sizeValue v) = some (word,false) ∧
      peek 2 x.after le i = Format.uint8.decode word := by
  obtain ⟨inputs,copy⟩ := done.placed le
  obtain ⟨word,enc,read⟩ := inputs.at_offset item
  rw [Nat.zero_add] at read
  have bound := entry_bound.mp ⟨_,item⟩
  have valid : i < x.initial.size := by
    rw [done.sizes.2.1,← done.sizes.2.2.2.1]; exact bound
  refine ⟨word,enc,?_⟩
  rw [copy.index inside,ite_eq_left valid,peek,read]

theorem Formed.padded {p x i} (done : Formed p x) (le : Bool)
    (added : p.size ≤ i) (inside : i < x.result.dest.size) :
    peek 2 x.after le i = sizeValue 0 := by
  have valid : x.initial.size ≤ i := done.sizes.2.1.symm ▸ added
  rw [(done.placed le).2.index inside,ite_eq_right (Nat.not_lt_of_ge valid)]

end JsProof.Test262.BufferMove
