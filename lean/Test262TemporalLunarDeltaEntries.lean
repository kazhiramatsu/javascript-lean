import Test262TemporalLunarDeltaBags

/-!
Object.entries allocates the key-value pairs and their outer array
after constructing the literals. The caller's array brand is projected
away here. The created arrays have no Temporal payload; all existing
Temporal objects and the new nested data properties are preserved.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl

variable {r : Host} {S : Type} {w t u : World S} {xs : List Row}

theorem literals (r : Host) (xs : List Row) (w : World S) :
    ∃ u : World S, Present r u.heap xs w.heap.nodes.length ∧ w.extendsHeap u := by
  induction xs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons x xs tail =>
    obtain ⟨a,here,wa,size⟩ := allocate r w x
    obtain ⟨b,rest,ab⟩ := tail a
    rw [size] at rest
    exact ⟨b,.more (here.keep fun i o h => (ab.2 i o h).1) rest,World.append wa ab⟩

def factory (r : Host) (S : Type) : Arrays.Factory S := ⟨some r.arrayProto,fun _ s => s⟩

theorem extra {h v : Heap S} {i fs ids es}
    (made : Enumerate.Rows (factory r S) i h fs ids v es) : v.extra = h.extra := by
  induction made with
  | done => rfl
  | next start _ ih => exact ih.trans (Enumerate.created start).brand

def exposed (w : World S) (h : Heap S) : World S :=
  {w with heap := h, internal := fun i => if i < w.heap.nodes.length then w.internal i else none}

structure ObjectEntries (r : Host) (xs : List Row) (w t : World S) : Prop where
  inner : Present r t.heap xs w.heap.nodes.length
  built : ∃ (u : World S) (j : ObjectId),
    Present r u.heap xs w.heap.nodes.length ∧ w.extendsHeap u ∧
    let fields := entries xs w.heap.nodes.length
    TagOrder.Listed (factory r S) (u.heap.allocate (bag r fields)).2
      u.heap.nodes.length fields t.heap j
  kept : w.extendsHeap t

theorem objectEntries (r : Host) (w : World S) (ok : TagOrder.ordinary (entries xs 0))
    (small : xs.length ≤ Arrays.maxLength) : ∃ t, ObjectEntries r xs w t := by
  obtain ⟨u,objects,ex⟩ := literals r xs w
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

end JsProof.Test262.TemporalLunarDelta
