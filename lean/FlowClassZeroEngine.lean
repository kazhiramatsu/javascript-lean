import FlowClassZeroCall
import FlowClassRegExpSlot

/-! Connect the dynamic getter and call dispatcher to both native matching and the surrounding global match loop. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpZero.ZeroFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpClosures (localVar write Reply unsupported)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey lastKey execKey)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringMatchIterator (builtinExec)
variable {h t : World} {s : Text} {c : Context} {p : Program}
  {i : ObjectId} {e : Effect} {v : V}

def methods (c : Context) : Flow.PatternActions.Methods State Empty Empty :=
  ⟨⟨StringScripts.StringFlow.get,callable c,invoke c⟩,getter c,fire⟩

theorem models (c) : Flow.PatternActions.Models machine (methods c) (native c) := by
  refine ⟨⟨StringCalls.ArgumentFlow.models.get,fun _ _ => rfl,?_⟩,handles c,fires⟩
  intro f self args h out t
  rw [Flow.Linear.runs_iff]
  exact (invoke_effect c f self args h) ▸ Iff.rfl

def engine (c : Context) :=
  Flow.PatternProtocol.install (methods c) (native c)
    (fun i => if i = c.id then some c.source.code else none) builtinExec

theorem engine_models (c) : Flow.PatternProtocol.Models machine (engine c) (ops c).exec :=
  Flow.PatternProtocol.installed (models c) _ _

def matchPlan (c : Context) (s : Text) : OutcomeCode V :=
  Flow.MatchSchedule.invoke (engine c) fire (ops c) (.object c.id) (text s)

theorem matches_iff {out} : Runs machine (matchPlan c s) h out t ↔
    Objects.RegExpMatches.Executed (ops c) h (.object c.id) (text s) (out,t) :=
  Flow.MatchSchedule.invoked (lib := ops c) (engine_models c) fires

end JsProof.Test262.RegExpZero.ZeroFlow
