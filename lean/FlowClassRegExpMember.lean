import FlowClassRegExpSlot
import FlowClassRegExpGoal

/-! Both test and exec evaluate the argument in the state that looked up
    the member. Only exec can expose the identity of a result array. -/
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
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)

def body (c : Context) : Method → V → Code (Objects.Completion V)
  | .exec,v => entry c v
  | .test,v => next (Flow.PatternProtocol.test
      (Flow.PatternProtocol.install methods ops c.slots builtinExec) c.library c.id v)
        fun b => .done (.normal (boolean b))

theorem body_iff (c m v) : Implements machine (body c m v) (fun h => call c m h v) := by
  cases m with
  | exec => exact entry_iff ..
  | test =>
    exact chain (Flow.PatternProtocol.test_iff
      (Flow.PatternProtocol.installed models c.slots builtinExec) c.id v)
      (g := fun b h => some (Objects.Completion.normal (boolean b),h))
      (fun _ => Implements.done _)

def member (c : Context) (m : Method) (arg : Code V) : Code (Objects.Completion V) :=
  (RegExpMatch.AccessFlow.check (m.lookup c.id)).bind fun _ =>
    arg.bind (body c m)

theorem member_effect {arg : Code V} {eval : Evaluate} (ok : ∀ h, effect arg h = eval h)
    (c m h) : effect (member c m arg) h = invoke c m h eval := by
  rw [member,(check_effect _ _).thenDo,invoke]
  cases (m.lookup c.id).check h
  · rfl
  apply receiving (ok h)
  intro v t
  exact effect_of_implements (body_iff c m v) t

theorem member_iff {arg : Code V} {eval : Evaluate} (ok : ∀ h, effect arg h = eval h)
    {c m h out t} : Runs machine (member c m arg) h out t ↔ Invoked c m h eval (out,t) := by
  rw [Flow.Linear.runs_iff,member_effect ok]
  refine ⟨invoked,?_⟩
  rintro ⟨hit,v,u,input,ran⟩
  rw [invoke,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr hit),input]
  exact call_iff.mpr ran

theorem fresh {c m h eval v t} (hit : Invoked c m h eval (.normal v,t)) :
    RegExpLiteral.LiteralFlow.FreshArray t v := by
  rintro i rfl
  cases m with
  | exec => exact origin hit
  | test =>
    obtain ⟨_,_,_,_,called⟩ := hit
    rw [Called] at called
    cases called with
    | normal _ pair => cases pair

end JsProof.Test262.RegExpCursor.CursorFlow
