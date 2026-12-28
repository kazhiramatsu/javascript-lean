import Test262TemporalMonthBounds
import ObjectEnumeratePair
import ObjectArrayBlock

/-!
Two distinct numeric property names. Prove their enumeration order and
the ordinary Set operations used when the source builds the object by
assignment. An inherited numeric setter is ruled out explicitly.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open Assign (indexKey)
open Arrays (indexKey_parses indexKey_injective index_rank)

def empty (r : Realm) : Object := {prototype := some r.objectProto}
def singleton (r : Realm) (p : Program) (a : ObjectId) :=
  (empty r).put (indexKey p.a.year) (.fresh (.object a))
def table (r : Realm) (p : Program) (a b : ObjectId) :=
  (singleton r p a).put (indexKey p.b.year) (.fresh (.object b))

variable {S : Type} {w : World S} {r : Realm} {p : Program}

theorem distinct (bounds : Bounds p) : indexKey p.b.year ≠ indexKey p.a.year :=
  fun eq => Nat.ne_of_lt bounds.2.1
    (indexKey_injective bounds.2.2.1.1.1 bounds.2.2.2.1.1 eq.symm)

structure Layout (r : Realm) (p : Program) (a b : ObjectId) : Prop where
  left : (table r p a b).own (indexKey p.a.year) = some (.fresh (.object a))
  right : (table r p a b).own (indexKey p.b.year) = some (.fresh (.object b))
  order : (table r p a b).ownKeys = [indexKey p.a.year,indexKey p.b.year]

theorem layout (r : Realm) (a b : ObjectId) (bounds : Bounds p) : Layout r p a b := by
  have ne := distinct bounds
  refine ⟨?_,Object.own_put ..,?_⟩
  · rw [table,Object.own_put_other _ (Ne.symm ne),singleton,Object.own_put]
  let ka := indexKey p.a.year
  let kb := indexKey p.b.year
  have ord : ka.rank ≤ kb.rank := by
    rw [index_rank (indexKey_parses bounds.2.2.1.1.1),
      index_rank (indexKey_parses bounds.2.2.2.1.1)]
    exact Nat.le_of_lt bounds.2.1
  have order : (table r p a b).creationOrder = [ka,kb] := by
    change List.map Prod.fst
      (if kb = ka then [(ka,Descriptor.fresh (.object b))]
       else [(ka,.fresh (.object a)),(kb,.fresh (.object b))]) = _
    rw [ite_eq_right ne]; rfl
  rw [Object.ownKeys,order]
  exact ite_eq_left ord

private theorem replace_new (xs : List Object) (o u : Object) :
    (xs ++ [o]).set xs.length u = xs ++ [u] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs ++ [o]).set xs.length u = _
    rw [ih]; rfl

def Writes (w : World S) (o : Object) (k : Key) (v : Objects.Value) :=
  let i := w.heap.nodes.length
  ∀ call, Objects.set call (w.push o none).heap i k v (.object i) 2 =
    some (.normal true,(w.push (o.put k (.fresh v)) none).heap)

theorem write {o parent : Object} {j k v} (node : w.heap.node j = some parent)
    (link : o.prototype = some j) (last : parent.prototype = none)
    (able : o.extensible = true) (first : o.own k = none) (next : parent.own k = none) :
    Writes w o k v := by
  let h := (w.push o none).heap
  let i := w.heap.nodes.length
  have own : h.node i = some o := w.heap.node_allocate o
  have miss : search h i k 2 = some none := search_iff.mp
    (.parent own first link (.missing (Heap.allocate_preserves node o) next last))
  intro call
  change Objects.set call h i k v (.object i) 2 = _
  rw [Objects.set,miss]
  change writeData h k v (.object i) = _
  have slot : o.replacement k v = some (.fresh v) := by
    rw [Object.replacement,first,ite_eq_left able]
  rw [writeData,own]
  dsimp only
  rw [slot]
  have replace : h.setNode i (o.put k (.fresh v)) = (w.push (o.put k (.fresh v)) none).heap := by
    dsimp only [h,i,Heap.setNode,World.push,Heap.allocate]
    rw [replace_new]
  exact congrArg some (congrArg (fun heap => (Completion.normal true,heap)) replace)

theorem computed (h : Live r p w) (ok : Bounds p) (a b : ObjectId) :
    Writes w (empty r) (indexKey p.a.year) (.object a) ∧
    Writes w (singleton r p a) (indexKey p.b.year) (.object b) := by
  obtain ⟨o,node,last,x,y⟩ := h.freeYears
  exact ⟨write node rfl last rfl rfl x,write node rfl last rfl
    (Object.own_put_other (empty r) (distinct ok) _) y⟩

end JsProof.Test262.TemporalMonth
