import Test262TemporalMonthTable

/-!
The entry pairs hold the original table values by reference. The
Object.entries execution records the key snapshot, descriptor reads,
value reads, two fresh pairs and the final dense result array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open Assign (indexKey)
open ArrayCallback.Dense (buffer)
open Enumerate (create ordinary item twoEvents Enumerates)
open GeneratorMeta (key)
variable {S : Type} {w t : World S} {r : Realm} {p : Program}
  {i a b : ObjectId}

def factory (r : Realm) : Arrays.Factory S :=
  ⟨some r.arrayProto,fun _ s => s⟩

def pair (r : Realm) (x y : Objects.Value) :=
  buffer (some r.arrayProto) [x,y]

def Pair (r : Realm) (w : World S) (i : ObjectId) (x y : Objects.Value) :=
  w.heap.node i = some (pair r x y)

theorem Pair.keep {x y} (h : Pair r w i x y) (e : w.extendsHeap t) : Pair r t i x y :=
  (e.2 _ _ h).1

theorem new_pair (r : Realm) (w : World S) (x y : Objects.Value) :
    ∃ i t, create (factory r) w.heap [x,y] = some (i,t.heap) ∧ Pair r t i x y ∧
      w.extendsHeap t := by
  let o := pair r x y
  exact ⟨w.heap.nodes.length,w.push o none,rfl,w.heap.node_allocate o,w.push_preserves o none⟩

def yearText (n : Nat) := Objects.Value.primitive (.text (decimal n))

def Entries (r : Realm) (p : Program) (w : World S) (i a b : ObjectId)
    (j x y : ObjectId) (t : World S) :=
  (∀ call : Calls S, Objects.Get call w.heap r.objectCtor (key "entries") (.object r.objectCtor)
    1 (.normal (.object r.entries),w.heap)) ∧
  (∀ call, Enumerates (ordinary (factory r) call Assign.noBox) w.heap (.enumerable .entries)
    (.object i) ⟨.normal j,t.heap,twoEvents i x y j (decimal p.a.year) (decimal p.b.year)
      (.object a) (.object b)⟩) ∧
  Pair r t x (yearText p.a.year) (.object a) ∧
  Pair r t y (yearText p.b.year) (.object b) ∧ Pair r t j (.object x) (.object y) ∧
  w.extendsHeap t

theorem entries (h : Live r p w) (bounds : Bounds p)
    (node : w.heap.node i = some (table r p a b)) :
    ∃ j x y t, Entries r p w i a b j x y t := by
  obtain ⟨x,u,first,px,e⟩ := new_pair r w (yearText p.a.year) (.object a)
  obtain ⟨y,v,second,py,g⟩ := new_pair r u (yearText p.b.year) (.object b)
  obtain ⟨j,t,both,pj,l⟩ := new_pair r v (.object x) (.object y)
  have ok := layout r a b bounds
  obtain ⟨o,hit,field⟩ := h.tools.entries
  refine ⟨j,x,y,t,fun _ => ⟨_,.own hit field,.data⟩,?_,(px.keep g).keep l,py.keep l,pj,
    World.append e (World.append g l)⟩
  intro call
  exact Enumerate.two_entries (x := decimal p.a.year) (y := decimal p.b.year) call node
    ok.order ok.left ok.right first second both

end JsProof.Test262.TemporalMonth
