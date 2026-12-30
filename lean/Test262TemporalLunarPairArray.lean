import Test262TemporalLunarPairInterpret

/-!
The loop reads each row by identity through a dense array. The
invariant records the length as well as the unconsumed suffix. It
continues to hold when later calls allocate new objects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLunarDelta (Preserves factory exposed)

variable {r : Host} {S : Type} {w t : World S} {xs : List Row} {i j n : Nat}

inductive Present (r : Host) (h : Heap S) : List Row → ObjectId → Prop where
  | done {i : ObjectId} : Present r h [] i
  | more {x : Row} {xs : List Row} {i : ObjectId} :
    h.node i = some (bag r x.fields) → Present r h xs (i+1) → Present r h (x::xs) i

theorem Present.keep {h t : Heap S} (a : Present r h xs i) (ex : Preserves h t) :
    Present r t xs i := by
  induction a with
  | done => exact .done
  | more head _ ih => exact .more (ex _ _ head) ih

theorem literals (r : Host) (xs : List Row) (w : World S) :
    ∃ u : World S, Present r u.heap xs w.heap.nodes.length ∧ w.extendsHeap u := by
  induction xs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons x xs ih =>
    let a := w.push (bag r x.fields) none
    obtain ⟨_,node,_,ex⟩ := w.push_state (bag r x.fields) none
    obtain ⟨t,rest,atEnd⟩ := ih a
    have len : a.heap.nodes.length = w.heap.nodes.length + 1 := by
      change (w.heap.nodes ++ [_]).length = _
      rw [List.length_append]; rfl
    rw [len] at rest
    exact ⟨t,.more (atEnd.2 _ _ node).1 rest,World.append ex atEnd⟩

def refs : List Row → ObjectId → List Objects.Value
  | [],_ => []
  | _::tail,i => .object i :: refs tail (i+1)

theorem count (xs : List Row) (i : Nat) : (refs xs i).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ xs ih => rw [refs,List.length_cons,ih,List.length_cons]

theorem atIndex (xs : List Row) (i n : Nat) (inRange : n < xs.length) :
    Enumerate.element (refs xs i) n = some (.object (i+n)) := by
  induction xs generalizing i n with
  | nil => cases inRange
  | cons _ xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [refs,Enumerate.element,ih (i+1) n (Nat.lt_of_succ_lt_succ inRange)]
      rw [Nat.add_assoc,Nat.add_comm 1]

structure Stream (h : Heap S) (j i n size : Nat) : Prop where
  width : ∃ a, h.node j = some a ∧ Arrays.lengthOf a = some (n+size,true)
  values : ∀ k, k < size → ∃ a, h.node j = some a ∧
    a.own (Assign.indexKey (n+k)) = some (Descriptor.fresh (.object (i+k)))

theorem Stream.keep {h u : Heap S} {len : Nat} (s : Stream h j i n len) (ex : Preserves h u) :
    Stream u j i n len := by
  obtain ⟨a,node,len⟩ := s.width
  refine ⟨⟨a,ex _ _ node,len⟩,fun k hk => ?_⟩
  obtain ⟨a,node,slot⟩ := s.values k hk
  exact ⟨a,ex _ _ node,slot⟩

theorem Stream.next {h : Heap S} {len : Nat} (s : Stream h j i n (len+1)) :
    TagOrder.Read h j n (.object i) ∧ Stream h j (i+1) (n+1) len := by
  obtain ⟨_,node,slot⟩ := s.values 0 (Nat.zero_lt_succ _)
  refine ⟨fun _ => ⟨_,.own node slot,.data⟩,?_,fun k hk => ?_⟩
  · rw [Nat.add_assoc,Nat.add_comm 1 len]
    exact s.width
  · rw [Nat.add_assoc,Nat.add_assoc i,Nat.add_comm 1 k]
    exact s.values (k+1) (Nat.succ_lt_succ hk)

structure ArrayLiteral (r : Host) (xs : List Row) (w t : World S) (j : Nat) : Prop where
  inner : Present r t.heap xs w.heap.nodes.length
  built : ∃ u : World S, Present r u.heap xs w.heap.nodes.length ∧ w.extendsHeap u ∧
    Enumerate.Created (factory r S) u.heap (refs xs w.heap.nodes.length) j t.heap
  stream : Stream t.heap j w.heap.nodes.length 0 xs.length
  kept : w.extendsHeap t

theorem arrayLiteral (r : Host) (w : World S) (small : xs.length ≤ Arrays.maxLength) :
    ∃ t j, ArrayLiteral r xs w t j := by
  obtain ⟨u,objects,ex⟩ := literals r xs w
  obtain ⟨j,t,h⟩ := Enumerate.create_small (factory r S) u.heap
    (vs:=refs xs w.heap.nodes.length) (by rw [count]; exact small)
  have made := Enumerate.created h
  have keep : Preserves u.heap t := fun _ _ node => made.preserves node
  refine ⟨exposed u t,j,objects.keep keep,⟨u,objects,ex,made⟩,⟨?_,?_⟩,
    World.append ex ⟨made.brand,?_⟩⟩
  · obtain ⟨a,node,_,len,_⟩ := made.length
    rw [count] at len
    rw [Nat.zero_add]
    exact ⟨a,node,len⟩
  · intro k hk
    obtain ⟨a,node,slot⟩ := made.index k (Nat.lt_of_lt_of_le hk small)
    rw [atIndex _ _ _ hk] at slot
    rw [Nat.zero_add]
    exact ⟨a,node,slot⟩
  · intro i o node
    refine ⟨keep i o node,?_⟩
    exact ite_eq_left (Heap.node_lt node)

end JsProof.Test262.TemporalLunarPair
