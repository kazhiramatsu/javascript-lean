import FlowClassFactoryDeny
import Test262ClassFactory

/-! Ordinary assertions and host observations share the same heap.
    Command execution never changes the domain assigned to a handle. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FactoryFlow
open Values Objects Factory
open Flow (Runs)

variable {w t : World} {xs ys : List Command} {events : List Event}

def ordinary (cmd : Fresh.Cmd) : Task Event :=
  (sub (FreshFlow.command emptyProgram cmd)).bind fun e => .done (.ordinary e)

def command : Command → Task Event
  | .action q => ordinary (.action q)
  | .compare l r => ordinary (.compare true l r)
  | .throws e q => (deny e q).bind fun domain => .done (.caught domain)

theorem command_iff {cmd : Command} {event : Event} :
    Runs machine (command cmd) w event t ↔ Factory.Passed w cmd event t := by
  constructor
  · intro run
    cases cmd with
    | action q =>
      obtain ⟨_,_,first,last⟩ := sub_bind.mp run
      cases last
      exact .action (FreshFlow.command_iff.mp first)
    | compare l r =>
      obtain ⟨_,_,first,last⟩ := sub_bind.mp run
      cases last
      exact .compare (FreshFlow.command_iff.mp first)
    | throws e q =>
      obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp run
      cases last
      exact .throws (deny_iff.mp first)
  · intro ok
    cases ok with
    | action h | compare h => exact sub_bind.mpr ⟨_,_,FreshFlow.command_iff.mpr h,.done⟩
    | throws h => exact Runs.bind_iff.mpr ⟨_,_,deny_iff.mpr h,.done⟩

def sequence (xs : List Command) : Task (List Event) := Flow.Events.compile command xs

theorem sequence_iff :
    Runs machine (sequence xs) w events t ↔ Factory.Completes w xs events t := by
  induction xs generalizing w events with
  | nil =>
    constructor
    · intro run; cases run; exact .done
    · intro ok; cases ok; exact .done
  | cons x xs ih =>
    rw [sequence,Flow.Events.cons]
    constructor
    · rintro ⟨_,_,_,head,tail,rfl⟩
      exact .next (command_iff.mp head) (ih.mp tail)
    · intro ok
      cases ok with
      | next a b => exact ⟨_,_,_,command_iff.mpr a,ih.mpr b,rfl⟩

def Evaluates (w : World) (xs : List Command) (events : List Event) (t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence xs) w) (Flow.VM.start (.done events) t)

theorem evaluates_iff :
    Evaluates w xs events t ↔ Factory.Completes w xs events t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Evaluates w (xs ++ ys) events t ↔
    ∃ first mid last, Evaluates w xs first mid ∧ Evaluates mid ys last t ∧
      events = first ++ last := Flow.Events.trace_append

theorem domains (ran : Evaluates w xs events t) :
    t.origins = w.origins ∧ t.handles = w.handles := (evaluates_iff.mp ran).domains

theorem caught_at {e : Factory.Expected} {q : Fresh.Call}
    (ran : Evaluates w (xs ++ .throws e q :: ys) events t) :
    ∃ before first domain after last d,
      Evaluates w xs first before ∧
      Runs machine (deny e q) before domain after ∧
      Runs FreshFlow.machine (FreshFlow.select q) before.state d after.state ∧
      lookup d.closure.ctx.owner w.origins = some domain ∧
      Runs FreshFlow.machine (FreshFlow.invokeFrom d q.post) after.state .typeError after.state ∧
      Evaluates after ys last t ∧ events = first ++ .caught domain :: last := by
  obtain ⟨_,_,_,_,_,pre,inv,post,order,origins⟩ := (evaluates_iff.mp ran).at_throws
  have thrown := deny_iff.mpr inv
  obtain ⟨_,selected,owner,called⟩ := callee thrown
  rw [origins] at owner
  exact ⟨_,_,_,_,_,_,evaluates_iff.mpr pre,thrown,selected,owner,called,evaluates_iff.mpr post,order⟩

end JsProof.Test262.Classes.FactoryFlow
