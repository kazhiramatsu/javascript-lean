import FlowClassRegExpSplitResult
import FlowClassRegExpClosureBody
import Test262RegExpSplitExec

/-! Split exec and ordinary RegExp closures share the same effects of a
    command prefix, including the writes before a throw. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpClosures (Activation Action Acted)
open RegExpClosures.ClosureFlow (Prefix command command_effect action_iff)

def executePlan (a : Activation) (e : Exit) : List Action → OutcomeCode V
  | [] => leave e
  | c :: rest => Flow.ObjectEffect.next (command a c) fun _ => executePlan a e rest

theorem executePlan_effect (a e cs h) : effect (executePlan a e cs) h = execute a e h cs := by
  induction cs generalizing h with
  | nil => exact leave_effect e h
  | cons c rest ih =>
    rw [executePlan,Flow.ObjectEffect.next,execute,Outcome.after]
    apply receiving (command_effect a c h)
    intro v t
    cases v with
    | normal => exact ih t
    | _ => rfl

theorem executePlan_iff {a e cs h out t} :
    Runs machine (executePlan a e cs) h out t ↔ Executed a e h cs (out,t) := by
  rw [Flow.Linear.runs_iff,executePlan_effect]
  refine ⟨executed,?_⟩
  have complete {h cs result} (done : Executed a e h cs result) :
      execute a e h cs = some result := by
    induction done with
    | done hit =>
      have last := leave_iff.mpr hit
      rw [Flow.Linear.runs_iff,leave_effect] at last
      exact last
    | next act _ ih =>
      have first := action_iff.mpr act
      rw [Flow.Linear.runs_iff,command_effect] at first
      rw [execute,first]
      exact ih
    | thrown act | error act =>
      have first := action_iff.mpr act
      rw [Flow.Linear.runs_iff,command_effect] at first
      rw [execute,first]
      rfl
  exact complete

theorem resume {a h u pre} (ran : Prefix a h pre u) (e rest result t) :
    Runs machine (executePlan a e (pre ++ rest)) h result t ↔ Runs machine (executePlan a e rest) u result t := by
  induction ran with
  | done => exact Iff.rfl
  | next first _ ih =>
    have beginning := action_iff.mpr first
    rw [Flow.Linear.runs_iff] at beginning
    rw [Flow.Linear.runs_iff,List.cons_append,executePlan,Flow.ObjectEffect.next,sequence,beginning]
    exact Flow.Linear.runs_iff.symm.trans ih

theorem raised {a h u pre c v t} (ran : Prefix a h pre u)
    (stop : Acted a u c (.throwValue v,t)) (e rest) :
    Runs machine (executePlan a e (pre ++ c :: rest)) h (.throwValue v) t :=
  (resume ran ..).mpr (Runs.bind (action_iff.mpr stop) .done)

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
