import FlowClassRegExpOperand

/-! Call intrinsic exec after lookup and evaluation of its operand. The
    matcher brand is read from the receiver and its result is projected
    to the externally visible array identity or null. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCursor.CursorFlow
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
open RegExpMatch.AccessFlow (path path_effect check_effect assign assign_effect assigned)
open RegExpOperand (Operand math pi update Updated)
open StringScripts.StringFlow (operand operand_effect)
open Flow.PatternActions (builtin builtin_iff)
open RegExpSteps (ops)

open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open Flow.PatternActions (text text_iff)

def methods : Flow.PatternActions.Methods StringScripts.State Empty Empty :=
  ⟨StringCalls.ArgumentFlow.methods,fire,fire⟩

theorem models : Flow.PatternActions.Models machine methods ops :=
  ⟨StringCalls.ArgumentFlow.models,fires,fires⟩

def exec (c : Context) (v : V) :=
  next (text methods.conversion ops.strings v) fun s => builtin methods ops c.code c.id s

theorem exec_iff (c : Context) (v : V) :
    Implements machine (exec c v)
      (fun h => RegExpCore.exec ops c.slots h (.object c.id) v) := by
  intro h out t
  dsimp only
  rw [RegExpCore.exec,c.branded]
  exact chain (text_iff (ops := ops.strings) models.conversion v)
    (k := fun s => builtin methods ops c.code c.id s)
    (g := fun s t => RegExpCore.run ops c.code t c.id s) (builtin_iff models c.code c.id)

def entry (c : Context) (v : V) : Code (Objects.Completion V) :=
  next (exec c v) fun result => .done (.normal (RegExpUnit.external result))

theorem entry_iff (c v) : Implements machine (entry c v) (fun h => call c .exec h v) :=
  chain (exec_iff c v)
    (g := fun a h => some (Objects.Completion.normal (RegExpUnit.external a),h))
    (fun _ => Implements.done _)

def request (c : Context) (arg : Operand) : Code (Objects.Completion V) :=
  (RegExpMatch.AccessFlow.check (Method.exec.lookup c.id)).bind fun _ =>
    (evaluate arg).bind (entry c)

theorem request_effect (c arg h) :
    effect (request c arg) h = invoke c .exec h arg.eval := by
  rw [request,(check_effect _ _).thenDo,invoke]
  cases (Method.exec.lookup c.id).check h
  · rfl
  apply receiving (evaluate_effect arg h)
  intro v t
  exact effect_of_implements (entry_iff c v) t

theorem request_iff {c arg h out t} : Runs machine (request c arg) h out t ↔
    Invoked c .exec h arg.eval (out,t) := by
  rw [Flow.Linear.runs_iff,request_effect]
  refine ⟨invoked,?_⟩
  rintro ⟨hit,v,u,eval,ran⟩
  rw [invoke,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr hit),eval]
  exact call_iff.mpr ran

end JsProof.Test262.RegExpCursor.CursorFlow
