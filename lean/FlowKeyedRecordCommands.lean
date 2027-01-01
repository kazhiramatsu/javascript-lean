import FlowKeyedRecordInspect

/-!
Bind values in the post-evaluation environment, preserving both
keyed tables and the set-like class registry. The coercion counter
uses the actual state after all preceding commands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRecordComposition
open Values Objects Flow.Linear KeyedRecord
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedGate (Trace)
variable {s t : KeyedRecord.State} {h u : World} {i : ObjectId} {v : V} {k : Key}
  {op : KeyedRecord.Operation} {c : Call} {e : KeyedRecord.Expr} {sh : KeyedRecord.Shape}
  {xs ys : List Cmd} {p : KeyedRecord.Program} {strict : Bool}


def bindName (x : String) (v : V) : Plan Unit :=
  .read fun s =>
    insist (ObjectBox.lookup s.heap x).isNone <|
    .write (s.update (ObjectBox.put s.heap x v)) (.done ())

theorem bind_eq (x : String) (v : V) (s : KeyedRecord.State) :
    store (bindName x v) s = s.bind x v := by
  rw [bindName,store_read,store_test,KeyedRecord.State.bind];rfl

def declare (sh : KeyedRecord.Shape) : Plan Unit :=
  .read fun s =>
    insist s.classInfo.isNone <|
    fetch (ClassBuild.build s.heap "MySetLike"
      ⟨ObjectBox.Brand.function.prototype,some ObjectBox.Brand.ordinary.prototype⟩) fun made =>
      .write {(s.update made.2) with classInfo := some (sh,made.1)} (.done ())

theorem declare_eq (sh : KeyedRecord.Shape) (s : KeyedRecord.State) :
    store (declare sh) s = s.declareClass sh := by
  rw [declare,store_read,store_test,KeyedRecord.State.declareClass]
  apply continue_eq
  intro _
  rw [store_fetch];rfl

def command : Cmd → Plan Unit
  | .declare x e => (value e).bind (bindName x)
  | .alias op => .read fun s =>
    fetch (locate s op) fun _ => bindName op.method.label (.object (method op))
  | .cls sh => declare sh
  | .beginCount => bindName "coercionCalls" (num 0)
  | .count n => .read fun s =>
    insist (decide (ObjectBox.lookup s.heap "coercionCalls" =
      some (.primitive (.number (.ofNat n))))) (.done ())
  | .inspect op k => inspect op k
  | .write x k v => write x k v
  | .rejects c => reject c

theorem command_eq (cmd : Cmd) (s : KeyedRecord.State) :
    store (command cmd) s = run s cmd := by
  cases cmd with
  | declare x e =>
    rw [command,run]
    apply store_on (value_eq ..)
    intro _ _;exact bind_eq ..
  | alias op =>
    rw [command,store_read,store_fetch,run]
    apply continue_eq;intro _;exact bind_eq ..
  | cls sh => exact declare_eq ..
  | beginCount => exact bind_eq ..
  | count n => rw [command,store_read,store_test,run];rfl
  | inspect op k => exact inspect_eq ..
  | write x k v => exact write_eq ..
  | rejects c => exact reject_eq ..

theorem command_iff {x : Cmd} : Trace (command x) s () t ↔ Step s t x := by
  rw [Trace,store_trace,command_eq,step_iff]

end JsProof.Test262.KeyedRecordComposition
