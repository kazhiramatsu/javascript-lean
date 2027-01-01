import FlowGeneratorMetaWrite

/-!
Check the stored descriptor before running the helper. Return the original
descriptor together with the actual heap after the optional write, read,
restoration and deletion. A names-only placeholder is outside this domain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (writeCheck deleteCheck)

def testSlot (i : ObjectId) (k : Key) (q : Probe) (old : V) (w c : Bool) : Code Descriptor :=
  insist (q.agrees old w c) <|
  (if q.writes then writer i k old w else .done ()).bind fun _ =>
    (if q.deletes then erase i k c else Flow.Plan.done ()).bind fun _ =>
      .done (.data old w false c)

def inspect (i : ObjectId) (k : Key) (q : Probe) : Code Descriptor :=
  .read fun s => fetch (s.heap.node i) fun obj => fetch (obj.own k) fun
    | .data old w false c => testSlot i k q old w c
    | _ => .blocked "hidden data property expected"

def probe (i : ObjectId) (k : Key) (q : Probe) : Code Descriptor :=
  .read fun s => insist (s.helpers == .property) <|
    match s.role i with
    | .names => .blocked "sparse names array"
    | _ => inspect i k q

theorem writes_eq (i : ObjectId) (k : Key) (q : Probe) (old : V) (w : Bool) (s : World) :
    effect (if q.writes then writer i k old w else .done ()) s =
      (if q.writes then writeCheck s.heap i k old w else some s.heap).map (replaceHeap s) := by
  cases q.writes with
  | false => rfl
  | true => exact writer_eq ..

theorem deletes_eq (i : ObjectId) (k : Key) (q : Probe) (c : Bool) (s : World) :
    effect (if q.deletes then erase i k c else .done ()) s =
      (if q.deletes then deleteCheck s.heap i k c else some s.heap).map (replaceHeap s) := by
  cases q.deletes with
  | false => rfl
  | true => exact erase_eq ..

theorem testSlot_eq (i : ObjectId) (k : Key) (q : Probe) (old : V) (w c : Bool) (s : World) :
    effect (testSlot i k q old w c) s = (do
      guard (q.agrees old w c)
      let ready ← if q.writes then writeCheck s.heap i k old w else some s.heap
      let final ← if q.deletes then deleteCheck ready i k c else some ready
      return (.data old w false c,{s with heap := final})) := by
  rw [testSlot]
  cases q.agrees old w c with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.sequence,writes_eq]
    cases q.writes with
    | false =>
      rw [ite_eq_right (by decide : false ≠ true)]
      dsimp only [Option.map,Option.bind_eq_bind,Option.bind,replaceHeap]
      rw [Flow.Linear.sequence,deletes_eq]
      dsimp only
      cases q.deletes <;> cases deleteCheck s.heap i k c <;> rfl
    | true =>
      rw [ite_eq_left rfl]
      cases writeCheck s.heap i k old w with
      | none => rfl
      | some ready =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind,replaceHeap]
        rw [Flow.Linear.sequence,deletes_eq]
        dsimp only
        cases q.deletes <;> cases deleteCheck ready i k c <;> rfl

theorem inspect_eq (i : ObjectId) (k : Key) (q : Probe) (s : World) :
    effect (inspect i k q) s = (do
      let obj ← s.heap.node i
      let .data old w false c ← obj.own k | none
      guard (q.agrees old w c)
      let ready ← if q.writes then writeCheck s.heap i k old w else some s.heap
      let final ← if q.deletes then deleteCheck ready i k c else some ready
      return (.data old w false c,{s with heap := final})) := by
  rw [inspect,effect]
  rcases s.heap.node i with _|obj
  · rfl
  dsimp only [fetch,Option.bind_eq_bind,Option.bind]
  rcases obj.own k with _|item
  · rfl
  cases item with
  | accessor => rfl
  | data old w e c => cases e <;> first | rfl | exact testSlot_eq ..

theorem probe_eq (i : ObjectId) (k : Key) (q : Probe) (s : World) :
    effect (probe i k q) s = q.run s i k := by
  rw [probe,effect,Probe.run]
  cases (s.helpers == .property) with
  | false => rfl
  | true => cases s.role i <;> first | rfl | exact inspect_eq ..

theorem probe_iff {i : ObjectId} {k : Key} {q : Probe} {s t : World} {d : Descriptor} :
    Runs machine (probe i k q) s d t ↔ q.run s i k = some (d,t) := by
  rw [Flow.Linear.runs_iff,probe_eq]

end JsProof.Test262.GeneratorMetaComposition
