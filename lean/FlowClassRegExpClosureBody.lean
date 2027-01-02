import FlowClassRegExpClosureAction
import Test262RegExpClosureDispatch

/-! Sequence the actual closure actions. A normal prefix hands its new heap to the continuation. A throwing action discards both the remaining actions and the return expression. -/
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

def leave (a : Activation) : Exit → OutcomeCode V
  | .raise => raise
  | .give x => (value a x).bind fun v => .done (.normal v)

theorem leave_effect (a e h) : effect (leave a e) h = finish a h e := by
  cases e with
  | raise => rfl
  | give x =>
    rw [leave,finish]
    apply receiving (value_effect a x h)
    intros
    rfl

def body (a : Activation) (e : Exit) : List Action → OutcomeCode V
  | [] => leave a e
  | c :: rest => Flow.ObjectEffect.next (command a c) fun _ => body a e rest

theorem body_effect (a e cs h) : effect (body a e cs) h = execute a e h cs := by
  induction cs generalizing h with
  | nil => exact leave_effect a e h
  | cons c rest ih =>
    rw [body,Flow.ObjectEffect.next,execute,Outcome.after]
    apply receiving (command_effect a c h)
    intro v t
    cases v with
    | normal => exact ih t
    | _ => rfl

theorem body_iff {a e cs h out t} :
    Runs machine (body a e cs) h out t ↔ Executed a e h cs (out,t) := by
  rw [Flow.Linear.runs_iff,body_effect]
  refine ⟨executed,?_⟩
  have complete {h cs result} (done : Executed a e h cs result) :
      execute a e h cs = some result := by
    induction done with
    | nil hit => exact hit
    | next act _ ih =>
      have first := action_iff.mpr act
      rw [Flow.Linear.runs_iff,command_effect] at first
      rw [execute,first]
      exact ih
    | raised act | failed act =>
      have first := action_iff.mpr act
      rw [Flow.Linear.runs_iff,command_effect] at first
      rw [execute,first]
      rfl
  exact complete

inductive Prefix (a : Activation) : World → List Action → World → Prop where
  | done : Prefix a h [] h
  | next : Acted a h c (.normal v,t) → Prefix a t rest u → Prefix a h (c :: rest) u

theorem resume {a h u pre} (ran : Prefix a h pre u) (e rest result t) :
    Runs machine (body a e (pre ++ rest)) h result t ↔ Runs machine (body a e rest) u result t := by
  induction ran with
  | done => exact Iff.rfl
  | next first _ ih =>
    have beginning := action_iff.mpr first
    rw [Flow.Linear.runs_iff] at beginning
    rw [Flow.Linear.runs_iff,List.cons_append,body,Flow.ObjectEffect.next,sequence,beginning]
    exact Flow.Linear.runs_iff.symm.trans ih

theorem raised {a h u pre c v t} (ran : Prefix a h pre u)
    (stop : Acted a u c (.throwValue v,t)) (e rest) :
    Runs machine (body a e (pre ++ c :: rest)) h (.throwValue v) t :=
  (resume ran ..).mpr (Runs.bind (action_iff.mpr stop) .done)

end JsProof.Test262.RegExpClosures.ClosureFlow
