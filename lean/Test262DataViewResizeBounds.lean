import Test262DataViewResizeAccess

/-! An invalid view throws TypeError even if the requested bytes still
fit the backing block. A valid view with a short span throws RangeError.
Value conversion for a mismatched numeric domain precedes both checks. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewResize
open Objects DataViews Resizable TypedArrayBrands

variable {s : Setup} {b : Block} {c : Call} {a : Access} {e : Effect}

theorem blocked (call : c.agrees = true) (bad : b.size < s.endByte) :
    Executes s b c (.failed .bounds) := by
  apply Executes.reject
  refine .rejected (branded s b).1 rfl (Call.payload call b) ?_
  change locate s.slot viewId (.live b.size) c.op c.index = _
  rw [locate,invalid_slot s _ bad]

theorem short_span (call : c.agrees = true) (valid : s.endByte ≤ b.size)
    (short : s.count.getD (b.size-s.offset) < c.index + c.op.format.width) :
    Executes s b c (.failed .range) := by
  apply Executes.reject
  refine .rejected (branded s b).1 rfl (Call.payload call b) ?_
  exact out_of_range (slot_size s _ valid) short

theorem mismatch {value : Numeric} (set : c.op.write = true) (seen : c.value = some value)
    (wrong : value.bigint ≠ c.op.format.big) :
    Executes s b c (.failed (.value .typeError)) := by
  apply Executes.reject
  refine .badValue (branded s b).1 rfl ?_
  rw [payload,set]
  dsimp only [Call.inputs]
  rw [seen]
  dsimp only
  rw [Numeric.convert,ite_eq_right wrong];rfl

theorem Call.in_bounds (ready : c.Prepared s b (.ok a)) :
    a.op = c.op ∧ a.buffer = bufferId ∧ a.position + c.op.format.width ≤ b.size := by
  obtain ⟨eq,n,load,bound⟩ := Prepares.safe ready
  change capacity b a.buffer = _ at load
  rw [capacity] at load
  split at load
  · rename_i same
    cases load
    exact ⟨eq,same,bound⟩
  · cases load

theorem Executes.safety {w : Update} (done : Executes s b c (.write w)) :
    w.span.buffer = bufferId ∧ w.span.start + w.span.width ≤ b.size ∧
    w.variableNaN = false := by
  cases done with
  | ready access performed =>
    cases performed with
    | write encoded fixed _ _ =>
      obtain ⟨op,buf,inside⟩ := Call.in_bounds access
      rw [(Access.updated encoded).2.1,Access.span,op]
      exact ⟨buf,inside,fixed⟩

theorem Executes.frame (done : Executes s b c e) {id : ObjectId} (other : id ≠ bufferId) (i : Nat) :
    (e.commit b).data id i = b.data id i := by
  cases e with
  | failed _ | read _ => rfl
  | write w =>
    obtain ⟨buf,_,_⟩ := done.safety
    exact (w.span.stores w.word b.data).outside _ _ (.inl (fun same => other (same.trans buf)))

theorem Executes.capacity (done : Executes s b c e) :
    (e.commit b).size = b.size ∧ (e.commit b).maximum = b.maximum := by
  cases done with
  | reject _ => exact ⟨rfl,rfl⟩
  | ready _ performed => cases performed <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.DataViewResize
