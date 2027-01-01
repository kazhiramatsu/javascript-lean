import FlowClassScheduleFields
import FlowClassDefaultBody

/-! A throw while computing a key prevents subsequent computed names.
    A throw inside an instance initializer instead retains earlier
    field definitions and counter side effects on the new receiver. -/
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
open ClassStatic.StaticFlow (blank blank_effect)
open ClassDefault.DefaultFlow (constructBase base_effect)

def expectThrow {A : Type} (check : World → Bool) : Objects.Completion A → Code Unit
  | .throwValue err => .read fun t =>
    insist (SuperErrors.byConstructor t err "Test262Error") <|
    insist (check t) (.done ())
  | _ => .blocked "expected a thrown Test262Error"

theorem throw_effect {A} (check h) (out : Objects.Completion A) :
    effect (expectThrow check out) h = (do
      let .throwValue err := out | none
      guard (SuperErrors.byConstructor h err "Test262Error")
      guard (check h)
      return h).map receipt := by
  cases out with
  | throwValue err =>
    rw [expectThrow,effect]
    dsimp only
    cases SuperErrors.byConstructor h err "Test262Error" <;> cases check h <;> rfl
  | _ => rfl

def failedKey (a : NameError) : Code Unit :=
  (blank "C").bind fun _ =>
  (names [a.first,a.next]).bind
    (expectThrow fun w =>
      decide (ObjectBox.lookup w "neverExecuted" = some (flag a.observed)))

theorem failed_key (a h) :
    effect (failedKey a) h = (a.run h).map receipt := by
  rw [failedKey,sequence,blank_effect,NameError.run]
  cases ClassStatic.blank h "C" with
  | none => rfl
  | some pair =>
    rcases pair with ⟨_,u⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,names_effect]
    cases ClassDefinition.capture plain eval u [a.first,a.next] with
    | none => rfl
    | some answer =>
      rcases answer with ⟨status,w⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [throw_effect]
      cases status <;> rfl

def failedInit (r : Raised) : Code Unit :=
  (blank "C").bind fun cls =>
  (save r.items).bind fun ps =>
  (fill true cls.ctor ps).bind fun _ =>
  (constructBase .empty [] cls.ctor).bind fun self =>
  (initializeFields false self ps).bind
    (expectThrow fun t => decide (ObjectBox.lookup t "x" = some (num r.expected)))

theorem failed_init (r : Raised) :
    effect (failedInit r) r.initial = r.run.map receipt := by
  rw [failedInit,sequence,blank_effect,Raised.run]
  cases ClassStatic.blank r.initial "C" with
  | none => rfl
  | some pair =>
    rcases pair with ⟨cls,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,save_effect]
    cases captureFields h r.items with
    | none => rfl
    | some pair =>
      rcases pair with ⟨ps,w⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,fill_effect]
      cases applyFields true cls.ctor w ps with
      | none => rfl
      | some t =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,receipt]
        rw [sequence,base_effect]
        cases ClassDefault.base .empty t [] cls.ctor with
        | none => rfl
        | some result =>
          rcases result with ⟨self,u⟩
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [sequence,fields_effect]
          cases ClassDefinition.stage false init self u ps with
          | none => rfl
          | some outcome =>
            rcases outcome with ⟨status,z⟩
            dsimp only [Option.bind_eq_bind,Option.bind_some]
            rw [throw_effect]
            cases status <;> rfl

end JsProof.Test262.ClassSchedule.ScheduleFlow
