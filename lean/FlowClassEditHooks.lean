import FlowClassEditWrite

/-! The profile assumes the pristine default constructor. Define
    fresh result slots separately from writes on the source object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EditScripts.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

def allocate (_ : ObjectId) (len : Nat) : ResultCode ObjectId :=
  if len ≤ Arrays.maxLength then
    .read fun h =>
      let o := Arrays.build (some ArrayScripts.arrayProto) len []
      (HookFlow.base.embed (SearchScripts.SearchFlow.allocate o)).bind fun _ =>
        .done (.normal h.nodes.length)
  else HookFlow.raise .rangeError

theorem allocate_effect (i len h) : effect (allocate i len) h = CallbackScripts.allocate h i len := by
  rw [allocate,CallbackScripts.allocate]
  by_cases room : len ≤ Arrays.maxLength
  · rw [ite_eq_left room,ite_eq_left room,effect,sequence,Flow.Linear.Cell.embedded]
    rfl
  rw [ite_eq_right room,ite_eq_right room]
  rfl

def create (i : ObjectId) (n : Nat) (v : V) : ResultCode Unit :=
  .read fun h => insist (ArrayScripts.isArray (project h) i) <|
    fetch (h.node i) fun o =>
      let k := Assign.indexKey n
      insist (o.extensible && (o.own k).isNone) <|
      fetch (updated o k (.fresh v) true) fun after =>
        .write (h.setNode i after) (.done (.normal ()))

theorem create_effect (i n v h) : effect (create i n v) h = CallbackScripts.create h i n v := by
  rw [create,effect,CallbackScripts.create]
  apply allowed
  intro _
  apply Reads.visit
  intro o
  apply allowed
  intro _
  apply Reads.visit
  intro _
  rfl

def convert (v : V) : ResultCode ArraySearch.Offset :=
  match v with
  | .primitive (.text s) =>
    if s.all CallbackScripts.allowed then HookFlow.number v else .done (.normal (.natural 0))
  | _ => HookFlow.number v

theorem convert_effect (v h) : effect (convert v) h = CallbackScripts.offset h v := by
  have same := HookFlow.number_effect v h
  cases v with
  | object | symbol => exact same
  | primitive d =>
    cases d with
    | text s =>
      rw [convert,CallbackScripts.offset]
      cases s.all CallbackScripts.allowed
      · rfl
      · exact same
    | _ => exact same

def methods : Flow.EditSchedule.Methods State Empty Empty where
  base := {HookFlow.methods with convert := convert}
  allocate := allocate
  create := create
  put := writeAt
  erase := deleteAt

theorem models : Flow.EditSchedule.Models machine methods ops := by
  constructor
  · refine ⟨HookFlow.models.box,HookFlow.models.get,HookFlow.models.has,?_⟩
    intro v h x t
    rw [Flow.Linear.runs_iff,methods,convert_effect]
    rfl
  · intro i len h x t
    rw [Flow.Linear.runs_iff,methods,allocate_effect]
    rfl
  · intro i n v h x t
    rw [Flow.Linear.runs_iff,methods,create_effect]
    rfl
  · intro i k v h x t
    rw [Flow.Linear.runs_iff,methods,write_effect]
    rfl
  · intro i k h x t
    rw [Flow.Linear.runs_iff,methods,delete_effect]
    rfl

end JsProof.Test262.EditScripts.EditFlow
