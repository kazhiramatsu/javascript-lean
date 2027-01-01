import FlowClassMethodInstance
import FlowClassErrorUnbound
import Test262ClassSuperConstruct

/-! The key in super[super()] could install a this binding. Reading
    this before the key fails, so that constructor subprogram is
    skipped and the catch sees the first ReferenceError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSuper.ParentFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open SuperErrors (child)
open SuperErrors.ErrorFlow (current current_iff caught caught_effect errorObject error_effect
  compare compare_effect)
open SuperMethod.MethodFlow (layout constructThis instance_effect)

def index : Code Answer :=
  (constructThis Delete.objectLayout child.1).bind fun id => .done (.normal (.object id))

theorem index_iff : Implements machine index asIndex := by
  intro h out t
  rw [Flow.Linear.runs_iff,index,sequence,instance_effect]
  unfold asIndex
  cases Delete.construct Delete.objectLayout child.1 h with
  | none => rfl
  | some r => cases r; rfl

def readEarly : Code Answer :=
  (layout (some Delete.objectLayout)).bind fun cls =>
    Flow.OrdinaryReference.evaluate plain noCalls cls.prototype current index

theorem early_read :
    effect readEarly SuperErrors.initial = beforeBinding := by
  rw [readEarly,sequence]
  change effect (Flow.OrdinaryReference.evaluate _ _ child.1.prototype _ _) child.2 = _
  exact effect_of_implements (Flow.OrdinaryReference.evaluate_iff _ no_calls
    current_iff index_iff) _

def handle (status : Answer) : Code V :=
  match status with
  | .normal _ => errorObject SuperErrors.testCtor
  | _ => caught status

theorem handle_effect (out h) :
    effect (handle out) h =
      match out with
      | .normal _ => SuperErrors.fresh h SuperErrors.testCtor
      | _ => SuperErrors.catchError h out := by
  cases out with
  | normal _ => exact error_effect _ _
  | typeError => exact caught_effect .typeError h
  | throwValue v => exact caught_effect (.throwValue v) h

def guardEarly (want : SuperErrors.Expected) : Code Unit :=
  readEarly.bind fun out =>
    (handle out).bind fun err => compare want err none

theorem guard_effect (want) :
    effect (guardEarly want) SuperErrors.initial =
      (early want).map (fun t => ((),t)) := by
  rw [guardEarly,early,sequence,early_read]
  cases beforeBinding with
  | none => rfl
  | some r =>
    rcases r with ⟨out,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence]
    have same := handle_effect out h
    cases out <;> dsimp only at same ⊢ <;> rw [← same]
    all_goals
      generalize effect (handle _) h = result
      cases result with
      | none => rfl
      | some r =>
        rcases r with ⟨err,t⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [compare_effect]
        cases want.agrees t err none <;> rfl

end JsProof.Test262.ClassSuper.ParentFlow
