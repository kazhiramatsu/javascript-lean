import Test262TemporalMonthEntries
import ObjectIteratorIndexedData
import ObjectAssignmentClose

/-!
An array iterator on a two-element array. Every next call reads the
length anew and allocates the iterator result on the current JS heap.
Read done before value. Only for-of requests the terminal result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open Iteration
open ArrayCallback.Dense (inherited)
open GeneratorMeta (key)
variable {S : Type} {w t : World S} {r : Realm} {p : Program}
  {x y v : Objects.Value} {i j k : ObjectId}

def iter (r : Realm) : Object := {prototype := some r.iterProto}

def Opened (r : Realm) (w : World S) (i j : ObjectId) (t : World S) :=
  (∀ call, Get call w.heap i (.symbol 2) (.object i) 2 (.normal (.object r.values),w.heap)) ∧
  j = w.heap.nodes.length ∧ t = w.push (iter r) none ∧
  (∀ call, Get call t.heap j (key "next") (.object j) 2 (.normal (.object r.next),t.heap))

theorem opened (h : EntryTools r w) (pairAt : Pair r w i x y) :
    Opened r w i w.heap.nodes.length (w.push (iter r) none) := by
  obtain ⟨proto,parent,slot⟩ := h.iterator
  obtain ⟨a,_,_,node,_,_,_,_,_,next,_⟩ := h.cursor
  have after := w.push_preserves (iter r) none
  refine ⟨?_,rfl,rfl,fun _ =>
    ⟨_,.parent (w.heap.node_allocate (iter r)) rfl rfl (.own (after.2 _ _ node).1 next),.data⟩⟩
  intro call
  exact inherited call (k:=.symbol 2) rfl (by intro;contradiction)
    (xs:=[x,y]) (by decide : 2 ≤ Arrays.maxLength) pairAt parent slot

def position (r : Realm) : Indexed.Layout := ⟨r.objectProto,r.arrayProto⟩
def running (w : World S) (i k : Nat) : Indexed.World S :=
  ⟨w.heap,⟨some i,.value,k⟩⟩

def pushResult (r : Realm) (w : World S) (v : Objects.Value) (done : Bool) :=
  w.push (IteratorResult.object r.objectProto v done) none

theorem data_read {o : Object} {d : Key} {a b c : Bool}
    (hit : w.heap.node i = some o) (slot : o.own d = some (.data v a b c)) :
    Indexed.read w.heap i d = some v := by
  have enough : 1 ≤ w.heap.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le i) (Heap.node_lt hit)
  have atKey := (Search.own (n:=0) hit slot).mono enough
  rw [Indexed.read,search_iff.mp atKey]
  rfl

theorem measured (h : Pair r w i x y) : Indexed.size w.heap i = some 2 := by
  have len := data_read (w:=w) (i:=i) (o:=pair r x y) h
    (d:=Assign.lengthKey) (v:=CountedLoop.value 2) (a:=true) (b:=false) (c:=false) rfl
  rw [Indexed.size,len]
  exact congrArg some (ArraySearch.length_nat (by decide : 2 ≤ ArraySearch.limit))

def Request (r : Realm) (i k : Nat) (w : World S) (v : Objects.Value) (t : World S) :=
  let j := w.heap.nodes.length
  Indexed.Step (Indexed.plain (position r)) (running w i k) (j,running t i (k+1)) ∧
  Indexed.read t.heap j IteratorResult.doneKey = some (.primitive (.flag false)) ∧
  Indexed.read t.heap j IteratorResult.valueKey = some v ∧ w.extendsHeap t

theorem pull (h : Pair r w i x y) (lt : k < 2)
    (own : (pair r x y).own (Assign.indexKey k) = some (.fresh v)) :
    Request r i k w v (pushResult r w v false) := by
  let o := IteratorResult.object r.objectProto v false
  let u := pushResult r w v false
  have result : u.heap.node w.heap.nodes.length = some o := w.heap.node_allocate _
  refine ⟨?_,data_read result (a:=true) (b:=true) (c:=true) rfl,
    data_read result (a:=true) (b:=true) (c:=true) rfl,w.push_preserves _ _⟩
  have length : (Indexed.plain (position r)).length (running w i k) i =
      some (2,running w i k) := by
    dsimp only [Indexed.plain,running]
    rw [measured h];rfl
  have cell := data_read (w:=w) (i:=i) (o:=pair r x y) h own
  have atKey : (Indexed.plain (position r)).element (running w i (k+1)) i k =
      some (v,running w i (k+1)) := by
    dsimp only [Indexed.plain,running]
    rw [cell];rfl
  exact Indexed.Step.emit (w:=running w i k) rfl length (by decide) lt
    (.value atKey)

theorem end_step (h : Pair r w i x y) :
    let t := pushResult r w .undef true
    let j := w.heap.nodes.length
    Indexed.Step (Indexed.plain (position r)) (running w i 2) (j,Indexed.stopped (running t i 2)) ∧
    Indexed.read t.heap j IteratorResult.doneKey = some (.primitive (.flag true)) ∧ w.extendsHeap t := by
  let o := IteratorResult.object r.objectProto .undef true
  have result : (pushResult r w .undef true).heap.node w.heap.nodes.length = some o :=
    w.heap.node_allocate _
  have length : (Indexed.plain (position r)).length (running w i 2) i =
      some (2,running w i 2) := by
    dsimp only [Indexed.plain,running]
    rw [measured h];rfl
  exact ⟨Indexed.Step.exhausted (w:=running w i 2) rfl length (by decide) (Nat.le_refl _),
    data_read result (a:=true) (b:=true) (c:=true) rfl,w.push_preserves _ _⟩

end JsProof.Test262.TemporalMonth
