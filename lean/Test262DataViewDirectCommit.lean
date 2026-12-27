import Test262DataViewDirectRequest

/-! A successful direct construction always supplies fixed slots and
a fresh address. The commit materializes exactly those slots in the
same Store used by the earlier view readers. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDirect
open Objects DataViews Construction TypedArrayBrands
open DataViewRange (State)

def commit (s : State) (v : Construction.View) : State :=
  let slot := v.slot
  {s with heap := s.heap.push (.dataView slot.buffer slot.offset (slot.fixed.getD 0))}

variable {args : Operands} {s t : State} {v : Construction.View} {construct : Bool}

def Succeeded (args : Operands) (construct : Bool) (v : Construction.View) (t : State) :=
  Constructs (args.input construct) fresh args.scope (.ok v,t)

theorem Succeeded.identity (ok : Succeeded args construct v t) :
    v.created.object = t.heap.next ∧ v.created.prototype = prototype := by
  obtain ⟨_,_,_,_,made,_⟩ := Constructs.success ok
  rw [fresh] at made
  obtain ⟨eq,state⟩ := Prod.mk.inj made
  have tag := Except.ok.inj eq
  rw [← tag,← state]
  exact ⟨rfl,rfl⟩

theorem Succeeded.fixed (ok : Succeeded args construct v t) :
    ∃ n, v.slot.fixed = some n := by
  obtain ⟨p,u,_,first,_,slot,_⟩ := Constructs.success ok
  rw [← slot]
  cases first with
  | checked _ _ _ _ _ length =>
    cases length with
    | supplied _ _ _ => exact ⟨_,rfl⟩
    | omitted _ => exact ⟨_,rfl⟩

theorem Succeeded.source (ok : Succeeded args construct v t) :
    args.object = .object v.slot.buffer ∧
    ∃ cap, args.scope.heap.node v.slot.buffer = some (.allocated (.buffer cap)) := by
  obtain ⟨p,u,_,first,_,slot,_⟩ := Constructs.success ok
  apply branded_iff.mp
  rw [← slot]
  cases first with
  | checked _ brand _ _ _ length =>
    cases length with
    | supplied _ _ _ => exact brand
    | omitted _ => exact brand

theorem Succeeded.materialized (ok : Succeeded args construct v t) :
    let h := (commit t v).heap
    h.next = v.created.object + 1 ∧
    DataViewTable.slots h v.created.object = some v.slot ∧
    h.slots v.created.object = none ∧
    (∀ i, i < v.created.object → h.node i = t.heap.node i) := by
  dsimp only [commit]
  rw [ok.identity.1,advances,DataViewTable.allocated,no_alias]
  obtain ⟨n,len⟩ := ok.fixed
  rw [len]
  have eq : Slot.mk v.slot.buffer v.slot.offset (some n) = v.slot := by
    rw [← len]
  exact ⟨rfl,congrArg some eq,rfl,fun _ old => previous _ old⟩

theorem Succeeded.buffer_identity (ok : Succeeded args construct v t) :
    let u := commit t v
    DataViews.get (DataViewTable.slots u.heap) u.observe (.object v.created.object) .buffer =
      .ok args.object := by
  dsimp only
  rw [DataViews.get,DataViews.read,ok.materialized.2.1,ok.source.1]
  rfl

theorem data_preserved {h : Store} (old : i < h.next)
    (hit : DataViewTable.slots h i = some slot) (next : Allocation) :
    DataViewTable.slots (h.push next) i = some slot := by
  rw [DataViewTable.slots,previous _ old]
  exact hit

theorem distinct_views (first : Succeeded args construct v t) {next : Construction.View}
    (second : Succeeded more create next u) (order : (commit t v).heap.next ≤ u.heap.next) :
    v.created.object < next.created.object := by
  rw [second.identity.1]
  rw [first.materialized.1] at order
  exact order

end JsProof.Test262.DataViewDirect
