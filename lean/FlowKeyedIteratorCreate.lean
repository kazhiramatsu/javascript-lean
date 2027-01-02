import FlowKeyedWalkCursor
import FlowKeyedTableCommands
import FlowLinearFrame
import FlowLinearChange
import Test262KeyedIterator

/-!
An iterator retains the owner's identity and its physical cursor. Allocation
uses the shared heap, then publishes the binding and the internal record.
The table itself is not copied.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedIteratorComposition
open Values Objects Flow.Linear KeyedIterator
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry Scan)
open KeyedGate (Trace)
variable {s t : KeyedIterator.State} {h u : KeyedTable.State} {x coll : String}
  {i : ObjectId} {v : V} {view w : View} {it : KeyedIterator.Iterator}
  {scan : Scan} {table : Keyed.Table} {dest : Dest} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedIterator.Program}


abbrev Plan := Code KeyedIterator.State

def data : Projection KeyedTable.State KeyedIterator.State :=
  projection KeyedIterator.State.data KeyedIterator.replace
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def ask {S A : Type} (q : Query.Op A) (next : A → Code S Unit) : Code S Unit :=
  (isolate () q).bind fun a => next a.1

theorem ask_eq {S A : Type} (q : Query.Op A) (next : A → Code S Unit) (s : S) :
    store (ask q next) s = (Query.eval q >>= fun a => store (next a) s) := by
  rw [ask,store_bind,isolate_eq,Query.result]
  cases Query.eval q <;> rfl

def install (it : KeyedIterator.Iterator) (x : String) : Plan Unit :=
  .read fun s =>
    let (i,h) := s.data.heap.allocate (Boxing.blank (iterProto it.kind))
    .write {s with data := {s.data with heap := h}} <|
    modify fun t =>
      let d := KeyedTable.assign t.data .mutableVar x (.object i)
      (KeyedIterator.State.store (KeyedIterator.replace t d) i it)

theorem install_eq (it : KeyedIterator.Iterator) (x : String) (s : KeyedIterator.State) :
    store (install it x) s = some (allocate s it x) := rfl

def beginIter (x coll : String) (view : View) : Plan Unit :=
  .read fun s =>
  insist (KeyedTable.writable s.data .mutableVar x) <|
  fetch (KeyedTable.bound s.data coll) fun i =>
  fetch (s.data.table i) fun table =>
  insist (decide (table.kind.weak = false)) <|
  ask (KeyedTableComposition.expect s.data.heap i (key view.label)
    (.object (method table.kind view))) fun _ =>
    install ⟨i,table.kind,canonicalView table.kind view,.openAt 0⟩ x

theorem begin_eq (x coll : String) (view : View) (s : KeyedIterator.State) :
    store (beginIter x coll view) s = make s x coll view := by
  rw [beginIter,store_read,store_test,make]
  apply continue_eq;intro _
  apply store_lookup;intro i
  apply store_lookup;intro table
  rw [store_test]
  apply continue_eq;intro _
  rw [ask_eq,KeyedTableComposition.expect_eq]
  apply continue_eq;intro _;exact install_eq ..

theorem created : Trace (beginIter x coll view) s () t ↔ Created s x coll view t := by
  rw [Trace,store_trace,begin_eq,make_iff]

end JsProof.Test262.KeyedIteratorComposition
