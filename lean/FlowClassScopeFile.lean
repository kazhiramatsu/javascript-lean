import FlowClassScopeCommand
import FlowClassEvents

/-! A file trace starts at the empty class world. Every command consumes
    its predecessor's exact state, including exception side effects. -/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)


variable {w t u : World} {xs ys : List Cmd} {events other : List Event}
  {p : PrivateScope.Program}

def sequence (xs : List Cmd) : WorldStep (List Event) := Flow.Events.compile command xs

theorem sequence_iff :
    Runs machine (sequence xs) w events t ↔ PrivateScope.Completes w xs events t := by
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

def Evaluates (w : World) (xs : List Cmd) (events : List Event) (t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence xs) w) (Flow.VM.start (.done events) t)

theorem evaluates_iff :
    Evaluates w xs events t ↔ PrivateScope.Completes w xs events t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Evaluates w (xs ++ ys) events t ↔
    ∃ first mid last, Evaluates w xs first mid ∧ Evaluates mid ys last t ∧
      events = first ++ last := Flow.Events.trace_append

theorem caught_at {c : Call} (ran : Evaluates w (xs ++ .throws c :: ys) events t) :
    ∃ before first reason h last,
      Evaluates w xs first before ∧
      Runs (slots before.state.functions) (invoke before.state c)
        before.state.heap (.error reason) h ∧
      Evaluates (before.withHeap h) ys last t ∧ events = first ++ .caught reason :: last := by
  obtain ⟨_,_,_,_,_,pre,inv,post,order⟩ := (evaluates_iff.mp ran).at_throws
  exact ⟨_,_,_,_,_,evaluates_iff.mpr pre,invoke_iff.mpr inv,evaluates_iff.mpr post,order⟩

def program (p : PrivateScope.Program) : WorldStep (List Event) :=
  (start p.base).bind fun _ => sequence p.cmds

def Execution (p : PrivateScope.Program) (events : List Event) (t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program p) initialWorld) (Flow.VM.start (.done events) t)

theorem execution_iff : Execution p events t ↔
    ∃ mid, Ready p.base mid ∧ PrivateScope.Completes mid p.cmds events t := by
  rw [Execution,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,init,rest⟩
    exact ⟨_,start_iff.mp init,sequence_iff.mp rest⟩
  · rintro ⟨_,init,rest⟩
    exact ⟨(),_,start_iff.mpr init,sequence_iff.mpr rest⟩

theorem unique (a : Execution p events t) (b : Execution p other u) :
    events = other ∧ t = u :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem count (a : Execution p events t) : events.length = p.cmds.length := by
  obtain ⟨_,_,rest⟩ := execution_iff.mp a
  exact Flow.Events.length (sequence_iff.mpr rest)

def Success (p : PrivateScope.Program) : Prop := ∃ events t, Execution p events t

theorem success_iff : Success p ↔ p.success := by
  constructor
  · rintro ⟨events,t,exec⟩
    obtain ⟨mid,a,b⟩ := execution_iff.mp exec
    exact ⟨mid,events,t,a,b⟩
  · rintro ⟨mid,events,t,a,b⟩
    exact ⟨events,t,execution_iff.mpr ⟨mid,a,b⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith PrivateScope.lexAll strict effective ts ∧
    PrivateScope.parse ts = some p ∧ p.cmds.any Cmd.observed = true ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ PrivateScope.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,live,ok⟩
    exact ⟨_,_,lex,parsed,live,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,live,ok⟩
    exact ⟨_,_,lex,parsed,live,success_iff.mpr ok⟩

end JsProof.Test262.Classes.ScopeFlow
