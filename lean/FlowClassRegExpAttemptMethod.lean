import FlowClassRegExpUnicodeMethod
import FlowClassRegExpAllocate
import Test262RegExpAttempt

/-! A single dispatch selects the code-point or code-unit engine.
    Projection to a Boolean keeps the same state as the intrinsic call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpAttempt.AttemptFlow
open Objects
open Values (Text)
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpCursor (Context Method)
open RegExpCursor.CursorFlow (methods models)
open RegExpMatch.AccessFlow (check check_effect checked)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms effect sequence)
open Flow.Effect (Implements)

def library (u : Bool) (c : Context) :=
  if u then Flow.PatternActions.unicodeMethods methods ops c.slots builtinExec
  else Flow.PatternProtocol.install methods ops c.slots builtinExec

theorem dispatches (u c) :
    Flow.PatternProtocol.Models machine (library u c) (dispatch u c) := by
  cases u
  · exact Flow.PatternProtocol.installed models c.slots builtinExec
  exact Flow.PatternActions.unicode_installed models c.slots builtinExec

def probe (u : Bool) (c : Context) (s : Text) : OutcomeCode Bool :=
  Flow.PatternProtocol.test (library u c) (dispatch u c) c.id (Strings.Composition.text s)

theorem probe_iff (u c s) :
    Implements machine (probe u c s)
      (fun h => RegExpUnit.test (dispatch u c) h (.object c.id) (Strings.Composition.text s)) :=
  Flow.PatternProtocol.test_iff (dispatches u c) c.id _

theorem executed {u c s h yes t} (size : Text.Representable s)
    (lookup : (Method.exec.lookup c.id).Read h) :
    Runs machine (probe u c s) h (.normal yes) t ↔
    ∃ a, Executed u c h s (.normal a,t) ∧ a.isSome = yes := by
  rw [probe_iff]
  dsimp only
  rw [agrees size lookup]
  constructor
  · cases hit : exec u c h s with
    | none => intro bad; cases bad
    | some out =>
      rcases out with ⟨answer,w⟩
      cases answer <;> intro ok <;> cases ok
      exact ⟨_,exec_iff.mp hit,rfl⟩
  rintro ⟨_,ran,rfl⟩
  rw [exec_iff.mpr ran]
  rfl

end JsProof.Test262.RegExpAttempt.AttemptFlow
