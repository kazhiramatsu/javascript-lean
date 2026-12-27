import Test262SpeciesProbeGate

/-! An invalid species rejects allocation at any requested size.
The methods below keep the entire state at the point of failure.
In particular map and filter never reach the callback or visit a key. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProbes
open Objects
open SpeciesScripts (ops species)
open SpeciesEdits (edit)

variable {h : Realm} {source candidate : ObjectId} {x : Values.Number} {cb : V}

theorem Invalid.callback (no : Invalid h source candidate x)
    (valid : SpeciesScripts.callable h cb = true) {method : ArrayCallback.Method}
    (allocates : ∀ len, ∃ count, method.allocation len = some count) :
    ArrayCallback.Executes ops h ⟨method,.object source,cb,none⟩ ⟨.typeError,h,[]⟩ := by
  apply ArrayCallback.Executes.typeError
  have ready := ArrayCallback.captured (ops := ops) (h := h) (t := h) (u := h) (v := h)
    (r := ⟨method,.object source,cb,none⟩) (i := source) (n := ArraySearch.truncate x)
    (size := .primitive (.number x)) rfl no.size rfl
  obtain ⟨n,bound⟩ := allocates (ArraySearch.toLength (ArraySearch.truncate x))
  have call : ops.callable h cb = true := valid
  have bad : ops.allocate h source n = some (.typeError,h) :=
    SpeciesScripts.allocates_iff.mpr (no.reject n)
  rw [ready,ArrayCallback.ready]
  dsimp only
  rw [ite_eq_left call,bound]
  dsimp only
  rw [bad]
  rfl

theorem Invalid.map (no : Invalid h source candidate x)
    (valid : SpeciesScripts.callable h cb = true) :
    ArrayCallback.Executes ops h ⟨.map,.object source,cb,none⟩ ⟨.typeError,h,[]⟩ :=
  no.callback valid fun n => ⟨n,(ArrayCallback.allocated_lengths n).1⟩

theorem Invalid.filter (no : Invalid h source candidate x)
    (valid : SpeciesScripts.callable h cb = true) :
    ArrayCallback.Executes ops h ⟨.filter,.object source,cb,none⟩ ⟨.typeError,h,[]⟩ :=
  no.callback valid fun n => ⟨0,(ArrayCallback.allocated_lengths n).2⟩

theorem Invalid.cut (no : Invalid h source candidate x) (m : ArrayEdit.Method) :
    SpeciesEdits.Executes species h source [] (.cut m) (.typeError,h) := by
  let r : ArrayEdit.Request := ⟨m,.object source,[]⟩
  let offset := ArraySearch.truncate x
  let len := ArraySearch.toLength offset
  let n := r.count len (ArrayEdit.relative len (.natural 0)) (.natural 0)
  have measured : ArrayEdit.measure (edit species) h source = some (.normal offset,h) := by
    rw [ArrayEdit.measured (ops := edit species) no.size]
    rfl
  have z : ArrayEdit.remaining (edit species) h r = some (.normal (.natural 0),h) := by
    cases m <;> rfl
  have bounded : len-n+r.items.length ≤ ArraySearch.limit := by
    have empty : r.items = [] := by cases m <;> rfl
    rw [empty]
    exact Nat.le_trans (Nat.sub_le len n) (ArraySearch.length_bounded offset)
  have abort : ArrayEdit.prepare (edit species) h r = some (.typeError,h) := by
    have bad : (edit species).allocate h source n = some (.typeError,h) :=
      SpeciesEdits.creates.mpr (no.reject n)
    rw [ArrayEdit.captured (ops := edit species) (h := h) (r := r) (t := h) (v := h) (x := .natural 0)
      (i := source) rfl measured (SpeciesEdits.undefined_zero h) z]
    unfold ArrayEdit.allocate
    rw [ite_eq_right (Nat.not_lt_of_le bounded),bad]
    rfl
  refine ⟨0,ArrayUpdate.Executes.typeError ?_,Nat.zero_le _⟩
  rw [ArrayUpdate.prepare]
  dsimp only
  rw [abort]
  rfl

theorem Invalid.concat (no : Invalid h source candidate x) (args : List V) :
    SpeciesEdits.Executes species h source args .concat (.typeError,h) := by
  have bad : (edit species).allocate h source 0 = some (.typeError,h) :=
    SpeciesEdits.creates.mpr (no.reject 0)
  refine ⟨0,ArrayConcat.Executes.typeError ?_,Nat.zero_le _⟩
  rw [ArrayConcat.beginCall]
  dsimp only [ArraySearch.toObject,Option.bind,Outcome.bind]
  change ((edit species).allocate h source 0).map _ = _
  rw [bad]
  rfl

theorem Invalid.edit (no : Invalid h source candidate x) (m : SpeciesEdits.Method) :
    SpeciesEdits.Executes species h source [] m (.typeError,h) := by
  cases m with
  | cut method => exact no.cut method
  | concat => exact no.concat []

end JsProof.Test262.SpeciesProbes
