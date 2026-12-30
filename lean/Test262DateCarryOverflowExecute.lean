import Test262DateCarryOverflowRealm

/-! Three operations in one heap. The final setUTCFullYear overwrites
a known zero value on a second fresh instance. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateCarryOverflow
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (table)
set_option exponentiation.threshold 4096

structure Static (p : Pair) (w : World Unit) : Prop where
  method : IntrinsicOwn.Reads w.heap table.realm.ctor (key "UTC") (.object 43)
  callable : table.realm.calls 43 = true
  args : Inputs w p
  computed : Calculation .staticUTC p.year.value p.month.value
  returned : Epoch.invalid.value = ClipWrite.arg p.expected

structure Direct (p : Pair) (w : World Unit) (i : ObjectId) (t : World Unit) : Prop where
  args : Inputs w p
  compute : Calculation .construct p.year.value p.month.value
  alloc : DateRealm.Created table.realm w .invalid i t
  read : DateTable.Read table t i .getTime .invalid .invalid
  returned : Epoch.invalid.value = ClipWrite.arg p.expected

structure Setter (p : Pair) (w : World Unit) (i : ObjectId) (mid t : World Unit) : Prop where
  birth : Construct (.millis 0) (.finite 0)
  alloc : DateRealm.Created table.realm w (.finite 0) i mid
  args : Inputs mid p
  writes : Written mid i p.year.value p.month.value t
  returned : Epoch.invalid.value = ClipWrite.arg p.expected
  prior : w.extendsHeap t

variable {w : World Unit} {p : Pair}

theorem statics (h : Ready w) (ok : valid p = true) : Static p w :=
  ⟨IntrinsicOwn.HasSlot.read h.date.slot,h.date.callable,inputs h _,
    calculation (correct ok).1 _,(correct ok).2⟩

theorem direct (h : Ready w) (ok : valid p = true) :
    ∃ i t, Direct p w i t ∧ Ready t := by
  obtain ⟨i,t,a⟩ := DateRealm.create h.date.table.base (show Epoch.invalid.Valid from trivial)
  have active := h.keep a.extendsOld
  exact ⟨i,t,⟨inputs h _,calculation (correct ok).1 _,a,
    DateTable.time active.date.table a.holds,(correct ok).2⟩,active⟩

theorem update (h : Ready w) (ok : valid p = true) :
    ∃ i mid t, Setter p w i mid t := by
  obtain ⟨i,mid,construct,created,_⟩ := DateTable.start h.date.table
    (show (Dates.Input.millis 0).eval = some (.finite 0) from rfl)
  have live := h.keep created.extendsOld
  have write := written live.date created.holds (correct ok).1
  refine ⟨i,mid,_,construct,created,inputs live _,write,(correct ok).2,
    created.extendsOld.1,fun j v node => ?_⟩
  have ne : j ≠ i := by
    intro eq
    rw [eq,created.fresh] at node
    cases node
  obtain ⟨same,old⟩ := created.extendsOld.2 j v node
  exact ⟨same,(write.retained.2 _ ne).trans old⟩

end JsProof.Test262.DateCarryOverflow
