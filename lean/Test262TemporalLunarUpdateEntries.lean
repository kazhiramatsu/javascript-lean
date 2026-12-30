import Test262TemporalLunarUpdateStep

/-!
Each value in the table is a fresh ordinary object. The entries array
retains the identity of each bag at its insertion-order position.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarUpdate
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed dateFields bag allRead readAll build Built)
open TemporalDistance (Host)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMerge (Calendars put)
open TemporalDistance (Live)
open TemporalLunarDelta (Preserves factory exposed extra)

def entries : List Row → ObjectId → Enumerate.Fields
  | [],_ => []
  | x::xs,i => (key x,.object i)::entries xs (i+1)

theorem names (xs : List Row) (i : ObjectId) :
    (entries xs i).map Prod.fst = xs.map key := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [entries,List.map_cons,List.map_cons,ih]

theorem ordinary (xs : List Row) (i j : ObjectId) :
    TagOrder.ordinary (entries xs i) = TagOrder.ordinary (entries xs j) := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    rw [entries,entries,TagOrder.ordinary,TagOrder.ordinary,names,names,ih (i+1) (j+1)]


variable {r : Host} {S : Type} {w t : World S} {xs : List Row} {p : Params} {i : ObjectId}

inductive Present (p : Params) (r : Host) (h : Heap S) : List Row → ObjectId → Prop where
  | done {i : ObjectId} : Present p r h [] i
  | more {x : Row} {xs : List Row} {i : ObjectId} :
    h.node i = some (bag r (fields p x)) → Present p r h xs (i+1) → Present p r h (x::xs) i

theorem Present.keep {h t : Heap S} (a : Present p r h xs i) (ex : Preserves h t) :
    Present p r t xs i := by
  induction a with
  | done => exact .done
  | more head _ ih => exact .more (ex _ _ head) ih

theorem literals (p : Params) (r : Host) (xs : List Row) (w : World S) :
    ∃ u : World S, Present p r u.heap xs w.heap.nodes.length ∧ w.extendsHeap u := by
  induction xs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons x xs ih =>
    let a := w.push (bag r (fields p x)) none
    obtain ⟨_,node,_,ex⟩ := w.push_state (bag r (fields p x)) none
    obtain ⟨t,rest,atEnd⟩ := ih a
    have len : a.heap.nodes.length = w.heap.nodes.length + 1 := by
      change (w.heap.nodes ++ [_]).length = _
      rw [List.length_append]; rfl
    rw [len] at rest
    exact ⟨t,.more (atEnd.2 _ _ node).1 rest,World.append ex atEnd⟩

structure ObjectEntries (p : Params) (r : Host) (xs : List Row) (w t : World S) : Prop where
  inner : Present p r t.heap xs w.heap.nodes.length
  built : ∃ (u : World S) (j : ObjectId),
    Present p r u.heap xs w.heap.nodes.length ∧ w.extendsHeap u ∧
    let fields := entries xs w.heap.nodes.length
    TagOrder.Listed (factory r S) (u.heap.allocate (bag r fields)).2
      u.heap.nodes.length fields t.heap j
  kept : w.extendsHeap t

theorem objectEntries (p : Params) (r : Host) (w : World S) (ok : TagOrder.ordinary (entries xs 0))
    (small : xs.length ≤ Arrays.maxLength) : ∃ t, ObjectEntries p r xs w t := by
  obtain ⟨u,objects,ex⟩ := literals p r xs w
  let fields := entries xs w.heap.nodes.length
  have order : TagOrder.ordinary fields = true := (ordinary xs _ 0).trans ok
  have bound : fields.length ≤ Arrays.maxLength := by
    have same := congrArg List.length (names xs w.heap.nodes.length)
    rw [List.length_map,List.length_map] at same
    rw [show fields.length = xs.length from same]
    exact small
  obtain ⟨t,j,done⟩ := TagOrder.entries order bound (factory r S) u.heap (some r.objectProto)
  obtain ⟨a,ids,es,rows,output,_⟩ := done.phase
  have keeps : Preserves u.heap t := fun _ _ node =>
    output.preserves (rows.kept (Heap.allocate_preserves node _))
  refine ⟨exposed u t,objects.keep keeps,⟨u,j,objects,ex,done⟩,World.append ex ⟨?_,?_⟩⟩
  · have h := extra rows
    exact output.brand.trans h
  · intro i o node
    refine ⟨keeps i o node,?_⟩
    exact ite_eq_left (Heap.node_lt node)

end JsProof.Test262.TemporalLunarUpdate
