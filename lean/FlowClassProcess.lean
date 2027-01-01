import FlowClassFieldFill
import FlowClassStaticDefine
import FlowClassDefaultBody
import Test262ClassProcess

/-! A common base-class execution with programmable name evaluation,
    key conversion and field initialization. Class publication lies
    strictly between static initialization and instance allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassProcess.ProcessFlow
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

structure Parts (A : Type) where
  name : A → Code (Objects.Completion V)
  key : V → Code (Objects.Completion Key)
  init : ObjectId → A → Code (Objects.Completion V)

structure Matches {A : Type} (p : Parts A) (r : Runner A) : Prop where
  name : Flow.FieldSchedule.Computes machine p.name r.name
  key : Flow.FieldSchedule.Converts machine p.key r.hooks
  init : Flow.FieldSchedule.Initializes machine p.init r.init

variable {A : Type} {p : Parts A} {r : Runner A}

def keys (p : Parts A) (items : List (Field A)) : Code (List (Pending A)) :=
  (Flow.FieldSchedule.capture p.name p.key items).bind fun
    | .normal ps => .done ps
    | _ => .blocked "expected normal field-name evaluation"

theorem keys_effect (ok : Matches p r) (items h) :
    effect (keys p items) h = r.keys h items := by
  rw [keys,sequence,effect_of_implements (Flow.FieldSchedule.capture_iff ok.name ok.key _),
    Runner.keys]
  cases ClassDefinition.capture r.hooks r.name h items with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def applyFields (p : Parts A) (stat : Bool) (id : ObjectId) (ps : List (Pending A)) : Code Unit :=
  (Flow.FieldSchedule.stage stat p.init id ps).bind fun
    | .normal () => .done ()
    | _ => .blocked "expected normal field initialization"

theorem apply_effect (ok : Matches p r) (stat id ps h) :
    effect (applyFields p stat id ps) h = (r.apply stat id h ps).map receipt := by
  rw [applyFields,sequence,effect_of_implements (Flow.FieldSchedule.stage_iff ok.init ..),
    Runner.apply]
  cases ClassDefinition.stage stat r.init id h ps with
  | none => rfl
  | some pair => rcases pair with ⟨⟨⟩|_|_,_⟩ <;> rfl

def run (p : Parts A) (items : List (Field A)) : Code Site :=
  (blank "C").bind fun cls =>
  (keys p items).bind fun ps =>
  (applyFields p true cls.ctor ps).bind fun _ =>
  .read fun w => .write (put w "C" (.object cls.ctor)) <|
  (ClassDefault.DefaultFlow.constructBase .empty [] cls.ctor).bind fun obj =>
  (applyFields p false obj ps).bind fun _ =>
  .read fun last => .write (put last "c" (.object obj)) (.done ⟨cls,obj⟩)

theorem run_effect (ok : Matches p r) (items h) :
    effect (run p items) h = r.run h items := by
  rw [run,sequence,blank_effect,Runner.run]
  cases ClassStatic.blank h "C" with
  | none => rfl
  | some pair =>
    rcases pair with ⟨cls,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,keys_effect ok]
    cases r.keys t items with
    | none => rfl
    | some captured =>
      rcases captured with ⟨ps,u⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,apply_effect ok]
      cases r.apply true cls.ctor u ps with
      | none => rfl
      | some w =>
        dsimp only [Option.map_some,receipt,Option.bind_eq_bind,Option.bind_some,effect]
        rw [sequence,ClassDefault.DefaultFlow.base_effect]
        cases ClassDefault.base .empty (put w "C" (.object cls.ctor)) [] cls.ctor with
        | none => rfl
        | some pair =>
          rcases pair with ⟨obj,start⟩
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [sequence,apply_effect ok]
          cases r.apply false obj start ps <;> rfl

theorem run_iff (ok : Matches p r) {s t h xs} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (run p xs) h)
      (Flow.VM.start (.done s) t) ↔ Finished r h xs s t := by
  rw [Flow.Linear.trace_iff,run_effect ok,ClassProcess.run_iff]

end JsProof.Test262.ClassProcess.ProcessFlow
