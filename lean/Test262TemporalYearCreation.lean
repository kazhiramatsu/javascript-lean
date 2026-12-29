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

def CalendarRead (c : Series) (k : CalendarYear.Kind) (field : Property) (getter : ObjectId)
    (w : World S) (i : ObjectId) (a : Answer) :=
  (∀ call : Calls S, call getter (.object i) [] w.heap = (.normal (value a),w.heap) →
    Get call w.heap i (key field.name) (.object i) 2 (.normal (value a),w.heap)) ∧
  enter w.slots (.require k.family) (.object i) [] w.heap
    (fun _ _ h => some (.normal (value a),h)) = some (.normal (value a),w.heap) ∧
  ∃ v, w.internal i = some v ∧ v.family = k.family ∧
    ∀ z, Series.Observed c v field z ↔ z = a

theorem inherited_read {c : Series} {k : CalendarYear.Kind} {field : Property}
    {getter : ObjectId} {proto : Family → ObjectId} {v : Payload}
    (first : Series.Starts c k y v) (state : World.Created w proto v i t)
    (access : IntrinsicOwn.HasSlot t.heap (proto k.family) (key field.name)
      (TemporalGetter.field getter)) :
    CalendarRead c k field getter t i (Series.read c y field) := by
  have family := first.kind
  obtain ⟨_,_,node,slot,brand,_⟩ := state
  rw [family] at node brand
  refine ⟨?_,accepted brand _ _ _,_,slot,family,first.getter _⟩
  intro call eq
  obtain ⟨proto,parent,own⟩ := access
  refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
  rw [← eq]
  exact Objects.Read.getter

def ReadResult (r : Realm) (p : Program) (w : World S) (i : ObjectId) (a : Answer) :=
  CalendarRead p.calendar p.kind p.property r.getter w i a

theorem read_result {strict : Bool} (live : Live r p w) (created : Construct strict r p y w i t) :
    ReadResult r p t i (Series.read p.calendar y p.property) := by
  obtain ⟨j,u,_,_,_,state⟩ := created.allocation
  exact inherited_read created.first state (live.keep created.preserved).field

end JsProof.Test262.TemporalYear
