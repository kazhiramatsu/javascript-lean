import FlowKeyedEachDispatch

/-!
Resolve the actual method before constructing any non-callable
argument. The receiver's table is validated in the post-argument
state. Dispatch produces both the ordered log and the final store.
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


def locate (s : KeyedEach.State) (x : String) : Query.Op Method :=
  fetch (KeyedTable.bound s.store x) fun i =>
  fetch (s.store.table i) fun row =>
  insist (decide (row.kind.weak = false)) <|
  (KeyedTableComposition.expect s.heap i (key "forEach") (.object (method row.kind))).bind fun _ =>
    .done ⟨i,row.kind⟩

theorem locate_eq (s : KeyedEach.State) (x : String) :
    Query.eval (locate s x) = KeyedEach.locate s x := by
  rw [locate,Query.lookup,KeyedEach.locate]
  apply continue_eq;intro _
  rw [Query.lookup];apply continue_eq;intro _
  rw [Query.test];apply continue_eq;intro _
  rw [Query.bind,KeyedTableComposition.expect_eq];rfl

def argument : Callback → Plan (Option Closure)
  | .named => .read fun s => fetch s.fn fun fn => .done (some fn)
  | .inlineFn f => .done (some f)
  | .noncallable x => insist (inert x)
      (data.lift (fun _ => none) (KeyedTableComposition.atom x))

theorem argument_eq (cb : Callback) (s : KeyedEach.State) :
    effect (argument cb) s = KeyedEach.argument s cb := by
  cases cb with
  | named => rw [argument,effect,JsProof.Flow.Linear.lookup,KeyedEach.argument];rfl
  | inlineFn => rfl
  | noncallable x =>
    rw [argument,JsProof.Flow.Linear.test,KeyedEach.argument]
    apply continue_eq;intro _
    rw [lift_eq,KeyedTableComposition.atom_eq]
    dsimp only [data,projection]
    cases KeyedTable.value s.store x <;> rfl

def invoke (strict : Bool) (c : Call) : Plan Result :=
  .read fun s =>
  (isolate () (locate s c.owner)).bind fun (m,_) =>
  (argument c.callback).bind fun fn =>
  .read fun t =>
  fetch (thisArg t c.receiver) fun v =>
  fetch (t.read m.owner m.kind) fun _ =>
    dispatch strict m v fn

theorem invoke_eq (strict : Bool) (c : Call) (s : KeyedEach.State) :
    effect (invoke strict c) s = (KeyedEach.invoke strict s c).map KeyedWalk.unpack := by
  rw [invoke,effect,JsProof.Flow.Linear.sequence,isolate_eq,Query.result,locate_eq,KeyedEach.invoke]
  cases KeyedEach.locate s c.owner with
  | none => rfl
  | some m =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [JsProof.Flow.Linear.sequence,argument_eq]
    cases KeyedEach.argument s c.callback with
    | none => rfl
    | some pair =>
      rcases pair with ⟨fn,t⟩
      dsimp only [Bind.bind,Option.bind,effect]
      rw [JsProof.Flow.Linear.lookup]
      cases thisArg t c.receiver with
      | none => rfl
      | some v =>
        dsimp only [Bind.bind,Option.bind]
        rw [JsProof.Flow.Linear.lookup]
        cases t.read m.owner m.kind with
        | none => rfl
        | some => exact dispatch_eq ..

theorem invoke_iff :
    Trace (invoke strict c) s (r.log,r.error) r.state ↔ Invoked strict s c r := by
  rw [Trace,trace_iff,invoke_eq,← KeyedEach.invoke_iff]
  cases KeyedEach.invoke strict s c with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩
  | some q =>
    cases q;cases r
    constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.KeyedEachComposition
