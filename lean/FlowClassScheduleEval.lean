import FlowClassUpdate
import FlowClassSeries
import FlowClassFieldFill
import FlowClassErrorCatch
import FlowClassStaticDefine
import Test262ClassSchedule

/-! The same expression plans run at name-capture and initializer
    time. Post-increment returns the old value. A helper's compound
    assignment retains the write while discarding the returned number. -/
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

abbrev Expr := Code (Objects.Completion V)

def update (x : String) : Expr :=
  let a := Test262.Update.actions ⟨x,[]⟩
  Flow.UpdateExpr.compile a (Flow.UpdateExpr.parts a) increment

theorem update_effect (x h) :
    effect (update x) h = Objects.Update.run (Test262.Update.actions ⟨x,[]⟩) increment h :=
  effect_of_implements (Flow.UpdateExpr.compiled Flow.UpdateExpr.matches_parts) _

def add (n : Nat) : Expr :=
  Flow.AssignExpr.compile (counter n)
    (Flow.AssignExpr.usingArithmetic (counter n) Test262.Compound.arithmetic) (.binary .add)

theorem add_effect (n h) :
    effect (add n) h = Objects.Compound.run (counter n) (.binary .add) h :=
  effect_of_implements (Flow.AssignExpr.compiled
    (Flow.AssignExpr.arithmetic_parts (a := counter n) (m := Test262.Compound.arithmetic)
      (fun _ _ _ _ => rfl))) _

def expression : Expression → Expr
  | .value v => .done (.normal v)
  | .read x => .read fun h => fetch (ObjectBox.lookup h x) fun v => .done (.normal v)
  | .post x => .read fun h =>
    match ObjectBox.lookup h x with
    | some (.primitive (.number _)) => update x
    | _ => .blocked "expected numeric class counter"
  | .setFlag b => .read fun h =>
    insist (ObjectBox.lookup h "neverExecuted").isSome <|
    .write (put h "neverExecuted" (flag b)) (.done (.normal (flag b)))
  | .step n => (add n).bind fun
    | .normal _ => .done (.normal .undef)
    | _ => .blocked "expected numeric addition"
  | .raise => (SuperErrors.ErrorFlow.errorObject SuperErrors.testCtor).bind fun err =>
    .done (.throwValue err)

theorem expr_effect (e h) : effect (expression e) h = eval h e := by
  cases e with
  | value _ => rfl
  | read x =>
    rw [expression,effect,eval]
    cases ObjectBox.lookup h x <;> rfl
  | post x =>
    rw [expression,effect,eval]
    cases ObjectBox.lookup h x with
    | none => rfl
    | some v =>
      cases v with
      | primitive d =>
        cases d with
        | number _ => exact update_effect x h
        | _ => rfl
      | _ => rfl
  | setFlag b =>
    rw [expression,effect,eval,Test262.Compound.write]
    cases (ObjectBox.lookup h "neverExecuted").isSome <;> rfl
  | step n =>
    rw [expression,sequence,add_effect,eval]
    cases Objects.Compound.run (counter n) (.binary .add) h with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl
  | raise =>
    rw [expression,sequence,SuperErrors.ErrorFlow.error_effect,eval]
    cases SuperErrors.fresh h SuperErrors.testCtor <;> rfl

theorem evaluates : Flow.FieldSchedule.Computes machine expression eval := by
  intro e h out t
  rw [Flow.Linear.runs_iff,expr_effect]

theorem initializes :
    Flow.FieldSchedule.Initializes machine (fun _ => expression) init :=
  fun _ e => evaluates e

end JsProof.Test262.ClassSchedule.ScheduleFlow
