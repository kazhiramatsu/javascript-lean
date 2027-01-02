import FlowClassEditEnds
import FlowClassEditTrace
import FlowLinearSnapshot
import FlowLinearFrame
import FlowKeyedWalkLive
import FlowKeyedTableCommands
import Test262KeyedEach

/-!
Array-backed observations use individual lookup, conversion, write
and deletion actions. Compute the operation's plan before executing
its edit schedule. The returned value belongs to the original plan.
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


abbrev Plan := Code KeyedEach.State

def data : Projection KeyedTable.State KeyedEach.State :=
  projection KeyedEach.State.store KeyedEach.State.update
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def heap : Projection World KeyedEach.State :=
  projection KeyedEach.State.heap KeyedEach.State.withHeap
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def editOps : JsProof.Flow.EditSchedule.Methods ObjectBox.State Empty Empty where
  base := {
    box := fun _ => .blocked "unexpected boxing"
    get := fun i k => .action (fun h => ops.base.get h i k) "array read"
    has := fun i k => .action (fun h => ops.base.has h i k) "array membership"
    convert := fun v => .action (fun h => toNumber h v) "array length" }
  allocate := fun _ _ => .blocked "unexpected allocation"
  create := fun _ _ _ => .blocked "unexpected property creation"
  put := fun i k v => .action (fun h => putArray h i k v) "array write"
  erase := fun i k => .action (fun h => eraseArray h i k) "array deletion"

theorem models : JsProof.Flow.EditSchedule.Models machine editOps ops := by
  open JsProof.Flow.Effect in
    exact ⟨⟨fun _ => Implements.blocked _,fun _ _ => Implements.action _ _,
      fun _ _ => Implements.action _ _,fun _ => Implements.action _ _⟩,
      fun _ _ => Implements.blocked _,fun _ _ _ => Implements.blocked _,
      fun _ _ _ => Implements.action _ _,fun _ _ => Implements.action _ _⟩

def edits (p : ArrayEnds.Plan) : Code World V :=
  (JsProof.Flow.EditSchedule.walk editOps p.script).bind fun tr =>
    match tr.result with
    | .normal () => .done p.answer
    | _ => .blocked "array update failed"

theorem edits_eq (p : ArrayEnds.Plan) (h : World) :
    effect (edits p) h = (do
      let tr ← ArrayEdit.perform ops h p.script
      let .normal () := tr.result | none
      return (p.answer,tr.heap)) := by
  have exactTrace : effect (JsProof.Flow.EditSchedule.walk editOps p.script) h =
      (ArrayEdit.perform ops h p.script).map fun tr => (tr,tr.heap) := by
    cases seen : ArrayEdit.perform ops h p.script with
    | some tr =>
      exact runs_iff.mp (JsProof.Flow.EditSchedule.forward models (ArrayEdit.perform_iff.mp seen))
    | none =>
      cases ran : effect (JsProof.Flow.EditSchedule.walk editOps p.script) h with
      | none => rfl
      | some pair =>
        have step := (JsProof.Flow.EditSchedule.back models (runs_iff.mpr ran)).1
        cases seen.symm.trans (ArrayEdit.perform_iff.mpr step)
  rw [edits,Flow.Linear.sequence,exactTrace]
  cases ArrayEdit.perform ops h p.script with
  | none => rfl
  | some tr =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    cases tr.result with
    | normal v => cases v;rfl
    | _ => rfl

def edit (i : ObjectId) (m : ArrayEnds.Method) (args : List V) : Code World V :=
  (JsProof.Flow.EditSchedule.ends editOps m (.object i) args).bind fun
    | .normal p => edits p
    | _ => .blocked "array preparation failed"

theorem edit_eq (i : ObjectId) (m : ArrayEnds.Method) (args : List V) (h : World) :
    effect (edit i m args) h = (do
      let (.normal p,t) ← ArrayEnds.prepare ops h m (.object i) args | none
      let trace ← ArrayEdit.perform ops t p.script
      let .normal () := trace.result | none
      return (p.answer,trace.heap)) := by
  rw [edit,Flow.Linear.sequence,implementation_eq (JsProof.Flow.EditSchedule.ends_iff models ..)]
  apply continue_eq; rintro ⟨out,t⟩
  cases out with
  | normal p => exact edits_eq p t
  | _ => rfl

def array (x : String) (m : ArrayEnds.Method) (args : List V) : Plan V :=
  .read fun s => fetch (KeyedTable.bound s.store x) fun i => heap.lift id (edit i m args)

theorem array_eq (x : String) (m : ArrayEnds.Method) (args : List V) (s : KeyedEach.State) :
    effect (array x m args) s = editArray s x m args := by
  rw [array,effect,editArray]
  apply lookup_eq;intro i
  rw [lift_eq,edit_eq]
  change Option.map _ (do
    let (.normal p,t) ← ArrayEnds.prepare ops s.heap m (.object i) args | none
    let trace ← ArrayEdit.perform ops t p.script
    let .normal () := trace.result | none
    return (p.answer,trace.heap)) = _
  cases ArrayEnds.prepare ops s.heap m (.object i) args with
  | none => rfl
  | some pair =>
    rcases pair with ⟨out,t⟩
    cases out with
    | normal p =>
      dsimp only [Bind.bind,Option.bind]
      cases ArrayEdit.perform ops t p.script with
      | none => rfl
      | some tr =>
        dsimp only [Bind.bind,Option.bind]
        cases tr.result with
        | normal v => cases v;rfl
        | _ => rfl
    | _ => rfl

theorem array_iff {m : ArrayEnds.Method} {args : List V} :
    Trace (array x m args) s v t ↔ EditedArray s x m args v t := by
  rw [Trace,trace_iff,array_eq,editArray_iff]

end JsProof.Test262.KeyedEachComposition
