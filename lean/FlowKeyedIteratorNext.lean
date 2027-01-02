import FlowKeyedIteratorPack

/-!
Resume looks up the iterator method, reads the current table and scans
only from the suspended position. A successful call preserves all tables
and all other cursors, even if its destination rebinds an existing name.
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


def tick (i : ObjectId) (it : KeyedIterator.Iterator) (table : Keyed.Table) (dest : Dest) :
    Plan Unit :=
  (KeyedWalk.advance table it.cursor).bind fun scan =>
  (data.lift id (complete it scan dest)).bind fun _ =>
    modify fun t => t.store i {it with cursor := scan.cursor}

theorem tick_eq (i : ObjectId) (it : KeyedIterator.Iterator) (table : Keyed.Table) (dest : Dest)
    (s : KeyedIterator.State) :
    store (tick i it table dest) s = KeyedIterator.advance s i it table dest := by
  rw [tick,store_continue (KeyedWalk.advance_eq ..)]
  rw [store_then,lift_store,complete_eq,KeyedIterator.advance]
  dsimp only [data,projection]
  cases pack s.data it (Keyed.advance table it.cursor) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,t⟩
    dsimp only [Bind.bind,Option.bind]
    cases binding t v dest <;> rfl

theorem tick_iff : Trace (tick i it table dest) s () t ↔
    KeyedIterator.Advanced s i it table dest t := by
  rw [Trace,store_trace,tick_eq,KeyedIterator.advance_iff]

theorem cursor (ran : Trace (tick i it table dest) s () t) :
    t.find i = some {it with cursor := (Keyed.advance table it.cursor).cursor} ∧
    ∀ j, i ≠ j → t.find j = s.find j := (tick_iff.mp ran).cursor

theorem still_closed {later : Keyed.Table}
    (ran : Trace (tick i {it with cursor := .closed} later dest) s () t) :
    t.find i = some {it with cursor := .closed} := (cursor ran).1

def resume (x : String) (dest : Dest) : Plan Unit :=
  .read fun s =>
  fetch (KeyedTable.bound s.data x) fun i =>
  fetch (s.find i) fun it =>
  ask (KeyedTableComposition.expect s.data.heap i (key "next") (.object (nextId it.kind))) fun _ =>
  fetch (s.data.table it.owner) fun table =>
  insist (decide (table.kind = it.kind)) (tick i it table.entries dest)

theorem resume_eq (x : String) (dest : Dest) (s : KeyedIterator.State) :
    store (resume x dest) s = KeyedIterator.next s x dest := by
  rw [resume,store_read,KeyedIterator.next]
  apply store_lookup;intro i
  apply store_lookup;intro it
  rw [ask_eq,KeyedTableComposition.expect_eq]
  apply continue_eq;intro _
  apply store_lookup;intro table
  rw [store_test,tick_eq]

theorem resumed : Trace (resume x dest) s () t ↔ Resumed s x dest t := by
  rw [Trace,store_trace,resume_eq,next_iff]

theorem preserves_tables (ran : Trace (resume x dest) s () t) :
    t.data.tables = s.data.tables := (resumed.mp ran).tables

end JsProof.Test262.KeyedIteratorComposition
