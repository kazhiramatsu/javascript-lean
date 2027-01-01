import FlowClassCopyMethods
import FlowClassLinearScope
import FlowLinearIsolate
import Test262YieldSpreadData

/-! Reserve a new identity before evaluating a literal. Object fields
    are sequential CreateDataProperty operations at that identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)

def store : Cell Data Classes.Store where
  get := Data.heap
  put d h := {d with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def field (i : ObjectId) (k : String) (v : Datum) : Code Data Unit :=
  (store.embed (Flow.PropertyTransfer.create i (.string (units k)) (.primitive v))).bind fun
    | .normal true => .done ()
    | _ => .blocked "failed data property"

theorem field_effect (i k v d) :
    effect (field i k v) d = (d.field i k v).map (fun t => ((),t)) := by
  rw [field,sequence,Cell.embedded,Flow.PropertyTransfer.create_effect,Data.field]
  dsimp only [store]
  cases Objects.Copy.create d.heap i (.string (units k)) (.primitive v) with
  | none => rfl
  | some r => rcases r with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def fields (i : ObjectId) : List (String × Datum) → Code Data Unit
  | [] => .done ()
  | (k,v)::tail => (field i k v).bind fun _ => fields i tail

theorem fields_effect (i pairs d) :
    effect (fields i pairs) d = (Data.fields i d pairs).map (fun t => ((),t)) := by
  induction pairs generalizing d with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨k,v⟩
    rw [fields,sequence,field_effect,Data.fields]
    cases d.field i k v with
    | none => rfl
    | some t => exact ih t

def object (pairs : List (String × Datum)) : Code Data ObjectId :=
  (emit Data.reserveObject).bind fun id =>
    (fields id pairs).bind fun _ => .done id

theorem object_effect (pairs d) : effect (object pairs) d = d.object pairs := by
  unfold object Data.object
  rw [sequence,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,fields_effect]
  cases Data.fields d.reserveObject.1 d.reserveObject.2 pairs <;> rfl

open Classes.PrivateGenerator (arrayFactory cells cells_literal)

def array (items : List Datum) : Code Data ObjectId :=
  (emit Data.reserveArray).bind fun i =>
  .read fun d =>
    fetch (arrayFactory.commit d.heap i (cells items)) fun h =>
      .write {d with heap := h} (.done i)

theorem array_effect (items d) : effect (array items) d = d.array items := by
  unfold array Data.array Classes.PrivateGenerator.materialize Objects.Arrays.Factory.create
  rw [sequence,Flow.Linear.emit_effect,(cells_literal _ _).run]
  dsimp only [Data.reserveArray,Option.bind_eq_bind,Option.bind_some]
  rw [effect]
  cases arrayFactory.commit (arrayFactory.reserve d.heap) d.heap.nodes.length (cells items) <;> rfl

end JsProof.Test262.YieldSpread.YieldFlow
