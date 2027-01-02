import FlowKeyedEachArrays
import FlowLinearChange

/-!
Install the actual array and collection objects and bind names only
after creation succeeds. A Set populated from the expects array walks
its materialized indices. Counter variables remain in the outer store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEachComposition
open Values Objects Flow.Linear KeyedEach
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)
open KeyedGate (Trace)
variable {s t : KeyedEach.State} {h u : World} {x : String} {i : ObjectId} {v : V}
  {site : Site} {f : KeyedEach.Frame} {e : Entry} {err : Option Fault}
  {c : Call} {r : KeyedEach.History} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedEach.Program}


def assign (b : Binding) (x : String) (v : V) : Plan Unit :=
  .read fun s => insist (KeyedTable.writable s.store b x)
    (.write (s.update (KeyedTable.assign s.store b x v)) (.done ()))

theorem assign_eq (b : Binding) (x : String) (v : V) (s : KeyedEach.State) :
    store (assign b x v) s = s.assign b x v := by
  rw [assign,store_read,store_test,KeyedEach.State.assign];rfl

def allocated (o : Object) := data.lift id (KeyedTableComposition.allocateObject o)

theorem allocated_eq (o : Object) (s : KeyedEach.State) :
    effect (allocated o) s = some (allocate s o) := rfl

def buffer (b : Binding) (x : String) (vs : List Datum) : Plan Unit :=
  fetch (Arrays.literal none (vs.map fun v => some (Value.primitive v))) fun o =>
    (allocated o).bind (assign b x)

theorem buffer_eq (b : Binding) (x : String) (vs : List Datum) (s : KeyedEach.State) :
    store (buffer b x vs) s = KeyedEach.buffer s b x vs := by
  rw [buffer,KeyedEach.buffer]
  apply store_lookup;intro o
  rw [store_bind,allocated_eq];exact assign_eq ..

def fromArray (x : String) : Plan Unit :=
  .read fun s =>
  fetch (KeyedTable.bound s.store "expects") fun i =>
  fetch (arraySize s i) fun n =>
    let src := KeyedTable.Source.iterable i n
    (data.lift id (KeyedTableComposition.create ⟨.set,none⟩ src)).bind fun owner =>
    .read fun t =>
    (isolate () (KeyedTableComposition.populate t.store .set owner src)).bind fun result =>
      .write (t.update (t.store.save owner .set result.1)) (assign .mutableVar x (.object owner))

theorem from_eq (x : String) (s : KeyedEach.State) :
    store (fromArray x) s = KeyedEach.fromArray s x := by
  rw [fromArray,store_read,KeyedEach.fromArray]
  apply store_lookup;intro i
  apply store_lookup;intro n
  dsimp only
  rw [store_bind,lift_eq,KeyedTableComposition.create_eq]
  dsimp only [data,projection]
  cases KeyedTable.build ⟨.set,none⟩ s.store (.iterable i n) with
  | none => rfl
  | some made =>
    rcases made with ⟨owner,h⟩
    dsimp only [Option.map,Bind.bind,Option.bind,id]
    rw [store_read,store_bind,isolate_eq,Query.result,KeyedTableComposition.populate_eq]
    dsimp only [KeyedEach.State.update]
    cases KeyedTable.fill {s.store with heap := h} .set owner (.iterable i n) with
    | none => rfl
    | some xs =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [store_write,assign_eq]

theorem from_iff : Trace (fromArray x) s () t ↔ FromArray s x t := by
  rw [Trace,store_trace,from_eq,fromArray_iff]

def increment (x : String) : Plan Unit :=
  .read fun s => fetch (s.count x) fun n =>
    insist (decide (n+1 < 2^53)) (.write (s.setCount x (n+1)) (.done ()))

theorem increment_eq (x : String) (s : KeyedEach.State) :
    store (increment x) s = s.increment x := by
  rw [increment,store_read,store_fetch,KeyedEach.State.increment]
  apply continue_eq;intro _;rw [store_test];rfl

end JsProof.Test262.KeyedEachComposition
