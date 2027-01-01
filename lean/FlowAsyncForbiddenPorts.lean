import FlowClassForbiddenCall
import FlowQueue
import Test262AsyncForbidden

/-!
The helper descriptor and counter share one state with the activation
and the promises. Host requests may alter the descriptor. Jobs may alter
only the promises and reports. Each embedding has its own typed reply.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForbiddenComposition
open Classes
open Classes.Restricted (Probe Own)
open AsyncForbidden (Job World Observation Check Frame Phase Safe)
open Flow (Runs)

structure State where
  helper : RestrictedFlow.World
  phase : Option Phase := none
  runtime : World := ⟨{},[]⟩

abbrev Request := Sum RestrictedFlow.Request Bool
abbrev Reply := Sum RestrictedFlow.Result (List Job)
abbrev Code := Flow.Plan State Request Reply

def host : Flow.Component RestrictedFlow.World RestrictedFlow.Request
    RestrictedFlow.Result State Request Reply where
  view := State.helper
  put s h := {s with helper := h}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := .inl
  pack := .inl
  unpack
    | .inl r => some r
    | .inr _ => none
  roundtrip _ := rfl

def fifo (compared : Bool) : Flow.Component World Unit (List Job) State Request Reply where
  view := State.runtime
  put s w := {s with runtime := w}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send _ := .inr compared
  pack := .inr
  unpack
    | .inr js => some js
    | .inl _ => none
  roundtrip _ := rfl

def expand : Flow.Expansion State Request Reply
  | .inl q => host.lift Sum.inl (RestrictedFlow.expand q)
  | .inr compared => (fifo compared).lift Sum.inr
      (QueueComposition.expansion (AsyncForbidden.machine compared) ())

abbrev machine := Flow.plain expand

theorem host_fits : host.Fits RestrictedFlow.machine machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem fifo_fits (c : Bool) :
    (fifo c).Fits (QueueComposition.machine (AsyncForbidden.machine c)) machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

def drain (c : Bool) : Code (List Job) := (fifo c).lift id QueueComposition.drain

variable {s t : State} {jobs : List Job}

theorem query_iff {b : Restricted.Indirect} {r : Restricted.Execution} :
    Runs machine (host.lift id (RestrictedFlow.query b)) s r t ↔
      r = b.execute s.helper.host ∧
      t = {s with helper := RestrictedFlow.revision b s.helper} := by
  rw [host_fits.iff]
  constructor
  · rintro ⟨_,_,run,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := RestrictedFlow.query_exact.mp run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,RestrictedFlow.query_exact.mpr ⟨rfl,rfl⟩,rfl,rfl⟩

theorem drain_iff {c : Bool} :
    Runs machine (drain c) s jobs t ↔
    Reactions.Runs (AsyncForbidden.machine c) s.runtime jobs t.runtime ∧
      {s with runtime := t.runtime} = t := by
  rw [drain,(fifo_fits c).runs_iff,QueueComposition.runs_iff]
  rfl

theorem drain_history (g ok c : Bool) (s : State) :
    Runs machine (drain c) {s with runtime := AsyncForbidden.opened g ok}
      (AsyncForbidden.history g ok c) {s with runtime := AsyncForbidden.closed g ok c} :=
  drain_iff.mpr ⟨AsyncForbidden.reactions g ok c,rfl⟩

end JsProof.Test262.AsyncForbiddenComposition
