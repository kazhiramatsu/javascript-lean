import Test262TemporalYearBag

/-!
From performs Get on the field bag and allocates a fresh branded result.
An inherited getter receives that result, including the year-month with
a non-ISO reference day. Its successful execution preserves the heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalYear
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key)
variable {S : Type} {w t : World S} {r : Realm} {p : Program} {y i : Nat}

def PayloadAt (p : Program) (y : Nat) := p.calendar.payload p.kind y

structure Construct (strict : Bool) (r : Realm) (p : Program) (y : Nat)
    (w : World S) (i : ObjectId) (t : World S) : Prop where
  lookup : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.target
  allocation : ∃ j u, TemporalTypes.Made r.base w (bag p y) j u ∧ Prepared u j p y ∧
    World.create u r.prototype (PayloadAt p y) = some (i,t) ∧
    World.Created u r.prototype (PayloadAt p y) i t
  first : Series.Starts p.calendar p.kind y (PayloadAt p y)
  preserved : w.extendsHeap t

theorem construct (strict : Bool) (h : Live r p w) (hy : y ≤ 2^53)
    (ok : p.calendar.valid p.kind y = true) : ∃ i t, Construct strict r p y w i t := by
  obtain ⟨j,u,alloc,obj,e⟩ := TemporalTypes.made r.base w (bag p y)
  have first := Series.starts ok
  obtain ⟨i,t,made,state⟩ := World.created u r.prototype first.valid
  refine ⟨i,t,h.lookup strict,⟨j,u,alloc,?_,made,state⟩,first,
    World.append e state.2.2.2.2.2.2⟩
  exact prepared obj (h.keep e).clean hy

def ReadResult (r : Realm) (p : Program) (w : World S) (i : ObjectId) (a : Answer) :=
  (∀ call : Calls S, call r.getter (.object i) [] w.heap = (.normal (value a),w.heap) →
    Get call w.heap i (key p.property.name) (.object i) 2 (.normal (value a),w.heap)) ∧
  enter w.slots (.require p.kind.family) (.object i) [] w.heap
    (fun _ _ h => some (.normal (value a),h)) = some (.normal (value a),w.heap) ∧
  ∃ v, w.internal i = some v ∧ v.family = p.kind.family ∧
    ∀ z, Series.Observed p.calendar v p.property z ↔ z = a

theorem read_result {strict : Bool} (live : Live r p w) (created : Construct strict r p y w i t) :
    ReadResult r p t i (Series.read p.calendar y p.property) := by
  obtain ⟨j,u,_,_,_,state⟩ := created.allocation
  have family := created.first.kind
  obtain ⟨_,_,node,slot,brand,_⟩ := state
  rw [family] at node brand
  refine ⟨?_,accepted brand _ _ _,_,slot,family,created.first.getter _⟩
  intro call eq
  obtain ⟨proto,parent,own⟩ := (live.keep created.preserved).field
  refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
  rw [← eq]
  exact Objects.Read.getter

end JsProof.Test262.TemporalYear
