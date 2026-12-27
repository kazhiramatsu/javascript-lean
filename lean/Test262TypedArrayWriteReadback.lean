import Test262TypedArrayWriteSet

/-! Readback and frame laws for a successful integer-indexed element
mutation. The view may be unaligned with the start of the byte block.
Only the selected span participates. The validity premise refers to
the state after coercion, including any intervening resize. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayWrite
open Objects TypedArrays DataViews
open TypedArrayIndex (Valid converted)
open Values (Number Datum)

variable {S : Type} {c : Layout} {s t : State S} {n : Number} {d e : Datum} {i j : Nat}

theorem Mutation.record (effect : Mutation c s n d t) : c.record t = c.record s := by
  rw [Layout.record,effect.frame.1];rfl

theorem Mutation.kept (effect : Mutation c s n d t) (valid : Valid (c.record s) n i) :
    Valid (c.record t) n i := by rw [effect.record];exact valid

theorem Mutation.readback (effect : Mutation c s n d t) (valid : Valid (c.record s) n i) :
    (c.snapshot t).value i = .primitive e ↔
      ByteConversions.Encoded (TypedArrayResize.format c.view.element)
        (converted c.view.element d) e := by
  obtain ⟨word,nan,encoded,store⟩ := effect.stored valid
  have fits : word < 256^((c.snapshot s).span i).width := by
    change word < 256^c.view.element.bytes
    rw [← (TypedArrayResize.codec _).1]
    exact (Format.encoded encoded).1
  change (TypedArrayResize.format c.view.element).decode
    (((c.snapshot s).span i).read t.bytes) = _ ↔ _
  rw [store.recovered,Nat.mod_eq_of_lt fits]
  constructor
  · exact fun seen => ⟨word,nan,encoded,seen⟩
  · rintro ⟨_,_,same,seen⟩
    have unique := Option.some.inj (encoded.symm.trans same)
    cases unique;exact seen

theorem disjoint (a : TypedArrayIndex.Snapshot) (earlier : i < j) :
    (a.span i).start + (a.span i).width ≤ (a.span j).start := by
  change a.record.view.offset + i*a.record.view.element.bytes + a.record.view.element.bytes ≤
    a.record.view.offset + j*a.record.view.element.bytes
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ earlier) _

theorem Mutation.other (effect : Mutation c s n d t) (valid : Valid (c.record s) n i)
    (ne : i ≠ j) : (c.snapshot t).value j = (c.snapshot s).value j := by
  obtain ⟨_,_,_,store⟩ := effect.stored valid
  apply congrArg (TypedArrayResize.format c.view.element).decode
  refine store.framed (b := (c.snapshot s).span j) ?_
  rcases Nat.lt_or_gt_of_ne ne with earlier | later
  · exact .inr (.inl (disjoint _ earlier))
  · exact .inr (.inr (disjoint _ later))

theorem Mutation.descriptor (effect : Mutation c s n d t) (valid : Valid (c.record s) n i)
    (encoded : ByteConversions.Encoded (TypedArrayResize.format c.view.element)
      (converted c.view.element d) e) :
    (c.snapshot t).descriptor n = some (.fresh (.primitive e)) := by
  rw [← (effect.readback valid).mpr encoded]
  exact TypedArrayIndex.descriptor_iff.mpr ⟨i,effect.kept valid,rfl⟩

end JsProof.Test262.TypedArrayWrite
