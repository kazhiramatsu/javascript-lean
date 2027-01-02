import FlowKeyedIteratorObserve

/-!
All ordinary collection commands and expected expressions run on the
same projected store as the iterator owner. Their writes are visible
to the next read.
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


def command : Command → Plan Unit
  | .regular cmd => data.lift id (KeyedTableComposition.command cmd)
  | .beginIter x coll view => beginIter x coll view
  | .declare x => .read fun s =>
    insist (KeyedTable.writable s.data .mutableVar x) (modify fun t => declare t x)
  | .next x dest => resume x dest
  | .compare x field expected => .read fun s =>
    ask (fieldValue s.data x field) fun v =>
      (data.lift id (KeyedTableComposition.atom expected)).bind fun w =>
        insist (decide (v = w)) (.done ())
  | .aliases b v c w => .read fun s => ask (sameMethod s.data b v c w) fun _ => .done ()
  | .parent b c => data.lift id (prototypeCheck b c)

theorem command_eq (s : KeyedIterator.State) (cmd : Command) : store (command cmd) s = run s cmd := by
  cases cmd with
  | regular cmd =>
    rw [command,lift_store,KeyedTableComposition.command_eq,run]
    dsimp only [data,projection]
    cases KeyedTable.run s.data cmd <;> rfl
  | beginIter => exact begin_eq ..
  | declare x => rw [command,store_read,store_test,run];rfl
  | next => exact resume_eq ..
  | compare x field expected =>
    rw [command,store_read,ask_eq,field_eq,run]
    apply continue_eq;intro v
    rw [store_bind,lift_eq,KeyedTableComposition.atom_eq]
    dsimp only [data,projection]
    cases KeyedTable.value s.data expected with
    | none => rfl
    | some pair =>
      rcases pair with ⟨w,u⟩
      dsimp only [Bind.bind,Option.bind,Option.map,id]
      rw [store_test];rfl
  | aliases => rw [command,store_read,ask_eq,same_eq,run];rfl
  | parent b c =>
    rw [command,lift_store,prototype_eq,run]
    dsimp only [data,projection]
    cases parent s.data b c <;> rfl

theorem step : Trace (command cmd) s () t ↔ Step s t cmd := by
  rw [Trace,store_trace,command_eq,step_iff]

end JsProof.Test262.KeyedIteratorComposition
