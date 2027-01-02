import FlowClassRegExpClosureInvoke
import FlowClassRegExpSlot

/-! Install the actual closure dispatcher in both the ordinary property machinery and dynamic exec. Keep the inherited conversion operations of this script realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

open StringMatchIterator (builtinExec)

def methods (x : Frame) : Flow.PatternActions.Methods State Empty Empty :=
  ⟨⟨StringScripts.StringFlow.get,callable x,callPlan x⟩,accessPlan x,accessPlan x⟩

theorem models (x : Frame) : Flow.PatternActions.Models machine (methods x) (core x) := by
  refine ⟨⟨StringCalls.ArgumentFlow.models.get,fun _ _ => rfl,?_⟩,accesses x,accesses x⟩
  intro f self args h out t
  rw [Flow.Linear.runs_iff]
  exact (call_effect x f self args h) ▸ Iff.rfl

def engine (x : Frame) :=
  Flow.PatternProtocol.install (methods x) (core x) (slots x) builtinExec

theorem engine_models (x : Frame) : Flow.PatternProtocol.Models machine (engine x) (ops x) :=
  Flow.PatternProtocol.installed (models x) (slots x) builtinExec

theorem dynamic_iff {x i b h self args out t} (found : x.method i = some b) :
    Runs machine (callPlan x (.object i) self args) h out t ↔
      Executed ⟨self,args⟩ b.result h b.actions (out,t) := by
  dsimp only [callPlan]
  rw [found,ite_eq_left (show (some b).isSome = true from rfl),invokePlan,found]
  exact body_iff

end JsProof.Test262.RegExpClosures.ClosureFlow
