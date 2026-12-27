import Test262DataViewRange

/-! One explicit host capability for fresh fixed-length ArrayBuffers.
Every accepted script has a successful occurrence. ID, slots, aliases
and unrelated buffer observations survive the detachment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDetach
open Objects DataViews DataViewRange

abbrev lexAll := DataViewScan.lexAll
abbrev Program := DataViewRange.Program
abbrev parse := DataViewRange.parse
def check := DataViewRange.checked true
def Pass := DataViewRange.PassWith true

structure Detached (before after : State) (ref : BufferRef) (obj : ObjectId) : Prop where
  resolved : before.buffer ref = some obj
  live : ∃ bytes, before.observe obj = .live bytes
  detached : after.observe obj = .detached
  aliases : after.heap = before.heap
  noRepeat : after.detach obj = none
  others : ∀ id, id ≠ obj → after.observe id = before.observe id

theorem successful {before after : State} {ref : BufferRef} {obj : ObjectId}
    (found : before.buffer ref = some obj) (ok : before.detach obj = some after) :
    Detached before after ref obj := by
  obtain ⟨live,same,removed,twice⟩ := detached_once ok
  exact ⟨found,live,removed,same,twice,fun _ different => other_buffer ok different⟩

theorem encountered {before after : State} {ss : Program} {events : List Event}
    (ok : Runs before ss events after) {ref : BufferRef}
    (seen : Statement.detach ref ∈ ss) : ∃ h t obj, Detached h t ref obj := by
  induction ok with
  | nil => cases seen
  | cons step _ ih =>
    cases seen with
    | head =>
      cases step with
      | detach found removed => exact ⟨_,_,_,successful found removed⟩
    | tail _ member => exact ih member

theorem requires_detachment {p : Program} (ok : check p = true) :
    ∃ ref h t obj, Statement.detach ref ∈ p ∧ Detached h t ref obj := by
  obtain ⟨_,_,verified⟩ := verified_iff.mp ok
  obtain ⟨ref,member⟩ := verified.required
  obtain ⟨_,_,_,found⟩ := encountered verified.execution member
  exact ⟨ref,_,_,_,member,found⟩

variable {h t : State} {ref : BufferRef} {obj view : ObjectId} {v : Slot}
    {receiver : Objects.Value} {op : Operation}

theorem Detached.still_branded (cut : Detached h t ref v.buffer)
    (seen : read (DataViewTable.slots h.heap) receiver = some (view,v)) :
    read (DataViewTable.slots t.heap) receiver = some (view,v) := by
  rw [cut.aliases,seen]

theorem Detached.metadata (cut : Detached h t ref v.buffer)
    (seen : read (DataViewTable.slots h.heap) receiver = some (view,v)) :
    let slots := DataViewTable.slots t.heap
    get slots t.observe receiver .buffer = .ok (.object v.buffer) ∧
    get slots t.observe receiver .byteLength = .error .bounds ∧
    get slots t.observe receiver .byteOffset = .error .bounds :=
  getter_detached (cut.still_branded seen) cut.detached

theorem Detached.before_range (cut : Detached h t ref v.buffer)
    (seen : read (DataViewTable.slots h.heap) receiver = some (view,v))
    {input : Conversions State} {i : Nat} {arg : Option Objects.Value} {mid : State}
    (index : input.index t = (.ok i,mid))
    (value : payload op input mid = (.ok arg,t))
    (load : input.observe t v.buffer = t.observe v.buffer) :
    prepare (DataViewTable.slots t.heap) receiver op input t = (.error .bounds,t) :=
  detached_after_conversion (cut.still_branded seen) index value (load.trans cut.detached)

theorem Detached.bad_index (cut : Detached h t ref v.buffer)
    (seen : read (DataViewTable.slots h.heap) receiver = some (view,v))
    {input : Conversions State} {error : DataViews.Error} {mid : State}
    (index : input.index t = (.error error,mid)) :
    prepare (DataViewTable.slots t.heap) receiver op input t = (.error (.index error),mid) :=
  index_first (cut.still_branded seen) index op

theorem Detached.bad_value (cut : Detached h t ref v.buffer)
    (seen : read (DataViewTable.slots h.heap) receiver = some (view,v))
    {input : Conversions State} {i : Nat} {error : DataViews.Error} {mid last : State}
    (index : input.index t = (.ok i,mid)) (set : op.write = true)
    (bad : input.value op.format.big mid = (.error error,last)) :
    prepare (DataViewTable.slots t.heap) receiver op input t = (.error (.value error),last) :=
  value_first (cut.still_branded seen) index set bad

theorem exclusive {p : Program} (ok : check p = true) : DataViewRange.check p = false := by
  obtain ⟨_,_,host⟩ := verified_iff.mp ok
  apply Bool.eq_false_iff.mpr
  intro success
  obtain ⟨_,_,ordinary⟩ := verified_iff.mp success
  cases host.linked.symm.trans ordinary.linked

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_with_cut bind comment tokens parsed ok strict

end JsProof.Test262.DataViewDetach
