import FlowKeyedEachInput

/-!
Each log entry is built before push. Updates resolve the target for
each operation using the current store. Absent a matching condition,
the entire update list is skipped without touching either collection.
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


def record (f : KeyedEach.Frame) : Log → Plan V
  | .receiver => .done f.self
  | .value => .done f.value
  | .pair => allocated (pair f)
  | .triple => allocated (triple f)

theorem record_eq (f : KeyedEach.Frame) (mode : Log) (s : KeyedEach.State) :
    effect (record f mode) s = some (KeyedEach.record s f mode) := by
  cases mode <;> rfl

def push (f : KeyedEach.Frame) (mode : Log) : Plan Unit :=
  (record f mode).bind fun v => (array mode.name .push [v]).bind fun _ => .done ()

theorem push_eq (f : KeyedEach.Frame) (mode : Log) (s : KeyedEach.State) :
    store (push f mode) s = KeyedEach.append s f mode := by
  rw [push,store_bind,record_eq,KeyedEach.append]
  dsimp only [Bind.bind,Option.bind]
  rw [store_bind,array_eq];rfl

theorem push_iff {mode : Log} : Trace (push f mode) s () t ↔ Appended s f mode t := by
  rw [Trace,store_trace,push_eq,append_iff]

def expected (f : KeyedEach.Frame) : Expect → Plan V
  | .shift => array "expects" .shift []
  | .localVar => fetch f.localValue .done
  | .undef => .done .undef
  | .outer x => .read fun s => fetch (s.get x) .done

theorem expected_eq (f : KeyedEach.Frame) (input : Expect) (s : KeyedEach.State) :
    effect (expected f input) s = KeyedEach.expected s f input := by
  cases input with
  | shift => exact array_eq ..
  | localVar => rw [expected,Flow.Linear.lookup,KeyedEach.expected];rfl
  | undef => rfl
  | outer => rw [expected,effect,Flow.Linear.lookup,KeyedEach.expected];rfl

def editOne (f : KeyedEach.Frame) (op : Edit) : Plan Unit :=
  .read fun s =>
  fetch (receiver s f op.target) fun i =>
  (data.lift id (KeyedTableComposition.send i op.call)).bind fun
    | .normal _ => .done ()
    | _ => .blocked "collection update threw"

def updates (f : KeyedEach.Frame) := KeyedSchedule.schedule (editOne f)

theorem updates_eq (f : KeyedEach.Frame) (edits : List Edit) (s : KeyedEach.State) :
    store (updates f edits) s = KeyedEach.updates f s edits := by
  induction edits generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change store ((editOne f op).bind fun _ => updates f rest) s = _
    rw [store_then,editOne,store_read,store_fetch,KeyedEach.updates]
    cases receiver s f op.target with
    | none => rfl
    | some i =>
      dsimp only [Bind.bind,Option.bind]
      rw [store_bind,lift_eq,KeyedTableComposition.send_eq]
      dsimp only [data,projection]
      cases KeyedTable.call s.store i op.call with
      | none => rfl
      | some result =>
        rcases result with ⟨r,t⟩
        cases r with
        | normal => exact ih (s.update t)
        | _ => rfl

theorem updates_append {first second : List Edit} :
    Trace (updates f (first ++ second)) s () t ↔
      ∃ u, Trace (updates f first) s () u ∧ Trace (updates f second) u () t := KeyedSchedule.append

def branch (f : KeyedEach.Frame) (test : When) (cmp : Datum) (edits : List Edit) : Plan Unit :=
  .read fun s => fetch (condition s f test cmp) fun yes =>
    if yes then updates f edits else .done ()

theorem branch_eq (f : KeyedEach.Frame) (test : When) (cmp : Datum) (edits : List Edit)
    (s : KeyedEach.State) :
    store (branch f test cmp edits) s = KeyedEach.branch s f test cmp edits := by
  rw [branch,store_read,KeyedEach.branch]
  apply store_lookup;intro yes
  cases yes with
  | true => exact updates_eq ..
  | false => rfl

end JsProof.Test262.KeyedEachComposition
