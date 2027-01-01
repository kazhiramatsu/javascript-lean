import FlowClassStampCommand
import FlowClassStampOrdering
import FlowClassEvents

/-! Constructor traces retain the effects of a failed installation.
    The two observations expose both the caught completion and the exact
    sequence of property keys observed by the proxy. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

variable {w t u : World} {xs ys : List Cmd} {events other : List Event}
  {p : Stamp.Program}

def sequence (p : Stamp.Program) (xs : List Cmd) : Task (List Event) := Flow.Events.compile (command p) xs

theorem sequence_iff :
    Runs machine (sequence p xs) w events t ↔ Stamp.Completes p w xs events t := by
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

def Evaluates (p : Stamp.Program) (w : World) (xs : List Cmd) (events : List Event) (t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence p xs) w) (Flow.VM.start (.done events) t)

theorem evaluates_iff :
    Evaluates p w xs events t ↔ Stamp.Completes p w xs events t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Evaluates p w (xs ++ ys) events t ↔
    ∃ first mid last, Evaluates p w xs first mid ∧ Evaluates p mid ys last t ∧
      events = first ++ last := Flow.Events.trace_append


theorem caught_at {kind : ErrorKind} {test : Stamp.Test}
    (ran : Evaluates p w (xs ++ .catches kind test :: ys) events t) :
    ∃ before first status after last,
      Evaluates p w xs first before ∧
      Runs machine (attempt p.decls test) before status after ∧
      kind.Caught after status ∧ status ≠ .normal () ∧
      Evaluates p after ys last t ∧ events = first ++ .caught kind :: last := by
  obtain ⟨_,_,_,_,_,pre,inv,ok,abrupt,post,order⟩ := (evaluates_iff.mp ran).at_throws
  exact ⟨_,_,_,_,_,evaluates_iff.mpr pre,attempt_iff.mpr inv,ok,abrupt,
    evaluates_iff.mpr post,order⟩

theorem log_at {keys : History}
    (ran : Evaluates p w (xs ++ .log keys :: ys) events t) :
    ∃ before first last, Evaluates p w xs first before ∧ before.log = keys ∧
      Evaluates p before ys last t ∧ events = first ++ .log keys :: last := by
  obtain ⟨_,_,_,pre,eq,post,order⟩ := (evaluates_iff.mp ran).at_log
  exact ⟨_,_,_,evaluates_iff.mpr pre,eq,evaluates_iff.mpr post,order⟩

def program (p : Stamp.Program) : Task (List Event) :=
  (body (setup p.decls)).bind fun _ => sequence p p.cmds

def Execution (p : Stamp.Program) (events : List Event) (t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program p) (World.init p.setup))
    (Flow.VM.start (.done events) t)

theorem execution_iff : Execution p events t ↔
    ∃ h, Declared (World.init p.setup).heap p.decls h ∧
      Stamp.Completes p {World.init p.setup with heap := h} p.cmds events t := by
  rw [Execution,Flow.VM.execution_iff,program,body_bind]
  constructor
  · rintro ⟨⟨⟩,_,init,rest⟩
    exact ⟨_,setup_iff.mp init,sequence_iff.mp rest⟩
  · rintro ⟨_,init,rest⟩
    exact ⟨(),_,setup_iff.mpr init,sequence_iff.mpr rest⟩

theorem unique (a : Execution p events t) (b : Execution p other u) :
    events = other ∧ t = u :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem count (a : Execution p events t) : events.length = p.cmds.length := by
  obtain ⟨_,_,rest⟩ := execution_iff.mp a
  exact Flow.Events.length (sequence_iff.mpr rest)

def Success (p : Stamp.Program) : Prop := ∃ events t, Execution p events t

theorem success_iff : Success p ↔ p.success := by
  constructor
  · rintro ⟨events,t,exec⟩
    obtain ⟨mid,a,b⟩ := execution_iff.mp exec
    exact ⟨mid,events,t,a,b⟩
  · rintro ⟨mid,events,t,a,b⟩
    exact ⟨events,t,execution_iff.mpr ⟨mid,a,b⟩⟩

def Pass (logs strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Stamp.lexAll strict effective ts ∧
    Stamp.parse ts = some p ∧ p.valid = true ∧ p.logs = logs ∧ Success p

theorem pass_iff {logs strict effective} :
    Pass logs strict effective ↔ Stamp.Pass logs strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,valid,scope,ok⟩
    exact ⟨_,_,lex,parsed,valid,scope,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,valid,scope,ok⟩
    exact ⟨_,_,lex,parsed,valid,scope,success_iff.mpr ok⟩

end JsProof.Test262.Classes.StampFlow
