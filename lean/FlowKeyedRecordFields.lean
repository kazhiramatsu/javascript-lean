import FlowKeyedRecordNumber
import FlowClassOrdinarySet
import FlowLinearChange

/-!
Ordinary property writes run on a projection of the entire
record state. Creating has and keys functions also installs their
return values in the object realm, in source order.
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


abbrev Plan := Code KeyedRecord.State

def heap : Projection World KeyedRecord.State :=
  projection KeyedRecord.State.heap KeyedRecord.State.update
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def data : Projection KeyedTable.State KeyedRecord.State :=
  projection KeyedRecord.State.data (fun s t => {s with data := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def set (i : ObjectId) (k : Key) (v : V) (fuel : Nat) :=
  Flow.OrdinaryAccess.set (S := ObjectBox.State) (Q := Empty) (R := Empty)
    (fun _ _ _ => .done (.throwValue .undef)) i k v (.object i) fuel

theorem set_eq (i : ObjectId) (k : Key) (v : V) (fuel : Nat) (h : World) :
    effect (set i k v fuel) h = Objects.set plain.calls h i k v (.object i) fuel := by
  have d : Flow.OrdinaryAccess.Dispatches machine
      (fun _ _ _ => .done (.throwValue .undef)) plain.calls :=
    fun _ _ _ => Flow.Effect.Implements.done _
  exact implementation_eq (Flow.OrdinaryAccess.set_iff d ..) h

def assign (i : ObjectId) (k : Key) (v : V) : Plan Unit :=
  .read fun s =>
  (heap.lift id (set i k v s.heap.nodes.length)).bind fun
    | .normal true => .done ()
    | _ => .blocked "property assignment failed"

theorem assign_eq (i : ObjectId) (k : Key) (v : V) (s : KeyedRecord.State) :
    store (assign i k v) s = s.assign i k v := by
  rw [assign,store_read,store_bind,lift_eq]
  change ((effect (set i k v s.heap.nodes.length) s.heap).map _ >>= _) = _
  rw [set_eq,KeyedRecord.State.assign]
  cases Objects.set plain.calls s.heap i k v (.object i) s.heap.nodes.length with
  | none => rfl
  | some pair =>
    obtain ⟨r,h⟩ := pair
    cases r with
    | normal b => cases b <;> rfl
    | _ => rfl

theorem assigned : Trace (assign i k v) s () t ↔ Assigned s i k v t := by
  rw [Trace,store_trace,assign_eq,assign_iff]

def fn (enabled : Bool) : Plan V :=
  if enabled then .read fun s =>
    let (i,h) := s.heap.allocate (ObjectBox.functionObject 0)
    let u := {h with extra := {h.extra with functions := (i,.undef)::h.extra.functions}}
    .write (s.update u) (.done (.object i))
  else .done .undef

theorem fn_eq (enabled : Bool) (s : KeyedRecord.State) :
    effect (fn enabled) s = some (function s enabled) := by
  cases enabled <;> rfl

def install (i : ObjectId) (shape : KeyedRecord.Shape) : Plan Unit :=
  (assign i Keyed.sizeKey (.primitive shape.size)).bind fun _ =>
  (fn shape.has).bind fun has =>
  (assign i Keyed.hasKey has).bind fun _ =>
  (fn shape.keys.isSome).bind fun keys =>
  (assign i Keyed.keysKey keys).bind fun _ =>
  modify fun u => {u with shapes := i::u.shapes}

theorem install_eq (i : ObjectId) (shape : KeyedRecord.Shape) (s : KeyedRecord.State) :
    store (install i shape) s = fields s i shape := by
  rw [install,fields,store_then,assign_eq]
  apply continue_eq
  intro a
  rw [store_bind,fn_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [store_then,assign_eq]
  apply continue_eq
  intro c
  rw [store_bind,fn_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [store_then,assign_eq];rfl

theorem installed : Trace (install i sh) s () t ↔ Fields s i sh t := by
  rw [Trace,store_trace,install_eq,fields_iff]

end JsProof.Test262.KeyedRecordComposition
