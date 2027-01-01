import FlowClassScheduleEval

/-! Retain the determined keys and initializer code. Both static
    initialization and later construction read the same list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSchedule.ScheduleFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq)

def names (xs : List Item) : Code (Objects.Completion (List Saved)) :=
  Flow.FieldSchedule.capture expression (Flow.FieldSchedule.key plain) xs

theorem names_effect (xs h) :
    effect (names xs) h = ClassDefinition.capture plain eval h xs :=
  effect_of_implements (Flow.FieldSchedule.capture_iff evaluates
    (Flow.FieldSchedule.key_iff plain) _) _

def save (xs : List Item) : Code (List Saved) :=
  (names xs).bind fun
    | .normal ps => .done ps
    | _ => .blocked "failed computed field name"

theorem save_effect (xs h) : effect (save xs) h = captureFields h xs := by
  rw [save,sequence,names_effect,captureFields]
  cases ClassDefinition.capture plain eval h xs with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def initializeFields (stat : Bool) (id : ObjectId) (ps : List Saved) :
    Code (Objects.Completion Unit) :=
  Flow.FieldSchedule.stage stat (fun _ => expression) id ps

theorem fields_effect (stat id ps h) :
    effect (initializeFields stat id ps) h = ClassDefinition.stage stat init id h ps :=
  effect_of_implements (Flow.FieldSchedule.stage_iff initializes stat id ps) _

def fill (stat : Bool) (id : ObjectId) (ps : List Saved) : Code Unit :=
  (initializeFields stat id ps).bind fun
    | .normal () => .done ()
    | _ => .blocked "unexpected initializer exception"

theorem fill_effect (stat id ps h) :
    effect (fill stat id ps) h = (applyFields stat id h ps).map receipt := by
  rw [fill,sequence,fields_effect,applyFields]
  cases ClassDefinition.stage stat init id h ps with
  | none => rfl
  | some pair => rcases pair with ⟨⟨⟩|_|_,_⟩ <;> rfl

theorem applied {stat id ps h t} :
    Flow.Runs machine (fill stat id ps) h () t ↔ Filled init id h (selected stat ps) t :=
  (Flow.Linear.Commands.exact_run (fill_effect stat id ps h)).trans applied_iff

theorem interrupted {stat id ps h t err} :
    Flow.Runs machine (initializeFields stat id ps) h (.throwValue err) t ↔
      Interrupted init id err h (selected stat ps) t :=
  Flow.FieldSchedule.interrupted initializes

end JsProof.Test262.ClassSchedule.ScheduleFlow
