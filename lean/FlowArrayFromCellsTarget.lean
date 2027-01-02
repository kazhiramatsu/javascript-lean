import FlowArrayFromTextRun
import Test262IteratorCells

/-! Keep the element destination roster separate from primitive wrapper
registration. The optional constructor argument determines whether Object
allocates an ordinary object or a wrapper for the supplied length. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCellsComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate)
open Flow (Runs)
open Objects (ObjectId Key Calls)
open Values (Datum)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells
open GeneratorMeta (V key)
variable {p : IteratorCells.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum} {ys : Elements}

open Flow.FromPlan (Port Models)

def fresh (size : Option Nat) : Code Memory (Objects.Completion ObjectId) :=
  (Flow.FromPlan.normal (Flow.FromPlan.arrayTarget Id.arrayProto size)).bind fun id =>
    .read fun t =>
      .write {t with extra := {t.extra with destinations := id::t.extra.destinations}}
        (.done (.normal id))

theorem fresh_effect (size : Option Nat) (h : Memory) :
    effect (fresh size) h = arrayTarget h size := by
  rw [fresh,Flow.FromPlan.normal,sequence,sequence,Flow.FromPlan.array_target,arrayTarget]
  cases ArrayFrom.arrayTarget Id.arrayProto h size with
  | none => rfl
  | some pair =>
    obtain ⟨answer,t⟩ := pair
    cases answer <;> rfl

def boxed (size : Option Nat) : Code Memory (Objects.Completion ObjectId) :=
  (Flow.ObjectWrapper.compile wrappers .construct ((size.map ArrayFrom.index).getD .undef)).bind
    fun out => .done out.1

theorem boxed_effect (size : Option Nat) (h : Memory) :
    effect (boxed size) h = objectTarget h size := by
  rw [boxed,sequence,Flow.ObjectWrapper.compiled,objectTarget]
  cases Objects.Boxing.run wrappers h .construct ((size.map ArrayFrom.index).getD .undef) <;> rfl

def allocate (c : V) (size : Option Nat) : Code Memory (Objects.Completion ObjectId) :=
  if c = .object Id.arrayCtor then fresh size
  else if c = .object Id.objectCtor then boxed size
  else .blocked "unsupported constructor"

theorem allocate_effect (c : V) (size : Option Nat) (h : Memory) :
    effect (allocate c size) h = construct h c size := by
  rw [allocate,construct]
  by_cases a : c = .object Id.arrayCtor
  · rw [ite_eq_left a,ite_eq_left a,fresh_effect]
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b : c = .object Id.objectCtor
  · rw [ite_eq_left b,ite_eq_left b,boxed_effect]
  rw [ite_eq_right b,ite_eq_right b]
  rfl

def port (call : Calls State) (object : Bool) : Port State :=
  Flow.FromPlan.target (hooks call) allocate (!object)

theorem models (call : Calls State) (object : Bool) :
    Models (port call object) (ops call object) := by
  cases object
  · exact Flow.FromPlan.models (hooks call) allocate true construct allocate_effect
  · exact Flow.FromPlan.models (hooks call) allocate false construct allocate_effect

end JsProof.Test262.IteratorCellsComposition
