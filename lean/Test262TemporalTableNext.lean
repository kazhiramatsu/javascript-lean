import Test262TemporalTableEntries

/-!
An array iterator over the actual list returned by Object.entries. The
length is read again with the current heap at every step, including the
final request. Each result object is fresh.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalTable
open Objects Objects.Temporal Iteration
open ArrayCallback.Dense (inherited buffer)
open TemporalMonth (Realm Live Opened Request iter running pushResult position data_read)
variable {S : Type} {w : World S} {r : Realm} {p : TemporalMonth.Program}
  {ids : List Objects.Value} {v : Objects.Value} {i k : ObjectId}

theorem start (h : Live r p w) (atArray : ArrayAt r w i ids)
    (small : ids.length ≤ Arrays.maxLength) :
    Opened r w i w.heap.nodes.length (w.push (iter r) none) := by
  obtain ⟨proto,parent,slot⟩ := h.iterator
  obtain ⟨a,_,_,node,_,_,_,_,_,next,_⟩ := h.cursor
  have after := w.push_preserves (iter r) none
  refine ⟨?_,rfl,rfl,fun _ =>
    ⟨_,.parent (w.heap.node_allocate (iter r)) rfl rfl (.own (after.2 _ _ node).1 next),.data⟩⟩
  intro call
  exact inherited call (k:=.symbol 2) rfl (by intro;contradiction)
    (xs:=ids) small atArray parent slot

theorem bound {n : Nat} (h : n ≤ Arrays.maxLength) : n ≤ ArraySearch.limit :=
  Nat.le_trans h (by decide)

theorem measured (h : ArrayAt r w i ids) (small : ids.length ≤ Arrays.maxLength) :
    Indexed.size w.heap i = some ids.length := by
  have len := data_read (w:=w) (i:=i) (o:=buffer (some r.arrayProto) ids) h
    (d:=Assign.lengthKey) (v:=CountedLoop.value ids.length) (a:=true) (b:=false) (c:=false) rfl
  rw [Indexed.size,len]
  exact congrArg some (ArraySearch.length_nat (bound small))

theorem present (r : Realm) (small : ids.length ≤ Arrays.maxLength) (lt : k < ids.length)
    (atIndex : Arrays.slot (ids.map some) k = some v) :
    (buffer (some r.arrayProto) ids).own (Assign.indexKey k) = some (.fresh v) := by
  rw [Arrays.literal_slot (literal r small) _ (Nat.lt_of_lt_of_le lt small),atIndex]
  rfl

theorem pull (h : ArrayAt r w i ids) (small : ids.length ≤ Arrays.maxLength)
    (lt : k < ids.length)
    (own : (buffer (some r.arrayProto) ids).own (Assign.indexKey k) = some (.fresh v)) :
    Request r i k w v (pushResult r w v false) := by
  let o := IteratorResult.object r.objectProto v false
  let u := pushResult r w v false
  have result : u.heap.node w.heap.nodes.length = some o := w.heap.node_allocate _
  refine ⟨?_,data_read result (a:=true) (b:=true) (c:=true) rfl,
    data_read result (a:=true) (b:=true) (c:=true) rfl,w.push_preserves _ _⟩
  have length : (Indexed.plain (position r)).length (running w i k) i =
      some (ids.length,running w i k) := by
    dsimp only [Indexed.plain,running]
    rw [measured h small];rfl
  have cell := data_read (w:=w) (i:=i) (o:=buffer (some r.arrayProto) ids) h own
  have atKey : (Indexed.plain (position r)).element (running w i (k+1)) i k =
      some (v,running w i (k+1)) := by
    dsimp only [Indexed.plain,running]
    rw [cell];rfl
  exact Indexed.Step.emit (w:=running w i k) rfl length (bound small) lt
    (.value atKey)

theorem stop (h : ArrayAt r w i ids) (small : ids.length ≤ Arrays.maxLength) :
    let t := pushResult r w .undef true
    let j := w.heap.nodes.length
    Indexed.Step (Indexed.plain (position r)) (running w i ids.length) (j,Indexed.stopped (running t i ids.length)) ∧
    Indexed.read t.heap j IteratorResult.doneKey = some (.primitive (.flag true)) ∧ w.extendsHeap t := by
  let o := IteratorResult.object r.objectProto .undef true
  have result : (pushResult r w .undef true).heap.node w.heap.nodes.length = some o :=
    w.heap.node_allocate _
  have length : (Indexed.plain (position r)).length (running w i ids.length) i =
      some (ids.length,running w i ids.length) := by
    dsimp only [Indexed.plain,running]
    rw [measured h small];rfl
  exact ⟨Indexed.Step.exhausted (w:=running w i ids.length) rfl length (bound small) (Nat.le_refl _),
    data_read result (a:=true) (b:=true) (c:=true) rfl,w.push_preserves _ _⟩

end JsProof.Test262.TemporalTable
