import FlowClassRegExpGoal
import Test262RegExpContext

/-! A test call fetches exec after converting its argument. The initial
    method selection and this second lookup consult their own heaps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpContext.ContextFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpCursor.CursorFlow (ArrayResult methods models committed)
open RegExpCursor (Method)
open RegExpSteps (ops)
open RegExpMatch.AccessFlow (check_effect)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_effect observe_iff)
open Flow.PatternActions (text text_iff localFlags local_iff)
open Objects.RegExpContext (Rule)
open RegExpCore (AnswerId)

def inspectPlan (i : ObjectId) : Method → Code Unit
  | .exec => .done ()
  | .test => RegExpMatch.AccessFlow.check (Method.exec.lookup i)

theorem inspect_effect (i m h) : Confirms h (inspectPlan i m) (inspectExec i h m) := by
  cases m
  · rfl
  · exact check_effect _ _

theorem checked_exec_iff {i m h} : inspectExec i h m = true ↔ CheckedExec i h m := by
  cases m with
  | exec => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | test => exact RegExpMatch.AccessFlow.checked

def run (p : Rule) (i : ObjectId) (m : Method) (v : Datum) :
    Code (Objects.Completion AnswerId) :=
  (RegExpMatch.AccessFlow.check (m.lookup i)).bind fun _ =>
    (text methods.conversion ops.strings (.primitive v)).bind fun
    | .normal s => (inspectPlan i m).bind fun _ => localFlags methods ops p i s
    | _ => .blocked "abrupt context subject conversion"

theorem run_effect (p i m v h) : effect (run p i m v) h = invoke p i m v h := by
  rw [run,(check_effect _ _).thenDo,invoke]
  cases (m.lookup i).check h
  · rfl
  apply receiving (effect_of_implements
    (text_iff (ops := ops.strings) models.conversion (.primitive v)) h)
  intro value t
  cases value with
  | normal s =>
    rw [(inspect_effect _ _ _).thenDo,effect_of_implements (local_iff models p i s)]
  | _ => rfl

theorem run_iff {p i m v h out t} :
    Runs machine (run p i m v) h out t ↔ Invoked p i m v h (out,t) := by
  rw [Flow.Linear.runs_iff,run_effect]
  refine ⟨invoked,?_⟩
  rintro ⟨first,s,u,converted,checked,hit⟩
  have string : Strings.toText ops.strings h (.primitive v) = some (.normal s,u) :=
    Strings.coerce_iff.mpr converted
  rw [invoke,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr first),string]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (checked_exec_iff.mpr checked)]
  exact Objects.RegExpContext.run_iff.mpr hit

theorem projected {p i m v h a t} (inv : Invoked p i m v h (.normal a,t)) :
    FreshArray t (project m a) := by
  intro j eq
  cases m with
  | test => cases eq
  | exec =>
    cases a with
    | none => cases eq
    | some id =>
      cases eq
      obtain ⟨_,_,_,_,_,_,access⟩ := inv
      cases access with
      | normal _ converted =>
        cases converted with
        | normal _ selected =>
          obtain ⟨_,_,finish⟩ := selected
          exact committed finish

end JsProof.Test262.RegExpContext.ContextFlow
