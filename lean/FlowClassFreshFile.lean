import FlowClassFreshCommand

/-! Complete command traces for class factories and lexically resolved
    private access, with exact heap, operands and caught exceptions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {w t u : World} {xs ys : List Cmd} {events other : List Event}
  {p : Fresh.Program}

def sequence (p : Fresh.Program) (xs : List Cmd) : Task (List Event) := Flow.Events.compile (command p) xs

theorem sequence_iff :
    Runs machine (sequence p xs) w events t ↔ Fresh.Completes p w xs events t := by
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

def Evaluates (p : Fresh.Program) (w : World) (xs : List Cmd) (events : List Event) (t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence p xs) w) (Flow.VM.start (.done events) t)

theorem evaluates_iff :
    Evaluates p w xs events t ↔ Fresh.Completes p w xs events t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Evaluates p w (xs ++ ys) events t ↔
    ∃ first mid last, Evaluates p w xs first mid ∧ Evaluates p mid ys last t ∧
      events = first ++ last := Flow.Events.trace_append


theorem caught_at {q : Fresh.Call} (ran : Evaluates p w (xs ++ .throws q :: ys) events t) :
    ∃ before first after last,
      Evaluates p w xs first before ∧
      Runs machine (invoke q) before .typeError after ∧
      Evaluates p after ys last t ∧ events = first ++ .caught :: last := by
  obtain ⟨_,_,_,_,pre,inv,post,order⟩ := (evaluates_iff.mp ran).at_throws
  exact ⟨_,_,_,_,evaluates_iff.mpr pre,invocation_iff.mpr inv,evaluates_iff.mpr post,order⟩

theorem compared_at {same : Bool} {l r : Fresh.Expr}
    (ran : Evaluates p w (xs ++ .compare same l r :: ys) events t) :
    ∃ before first x mid y after last,
      Evaluates p w xs first before ∧ Runs machine (value p.factory l) before x mid ∧
      Runs machine (value p.factory r) mid y after ∧ Compared same x y ∧
      Evaluates p after ys last t ∧ events = first ++ .compared same x y :: last := by
  obtain ⟨_,_,_,_,_,_,_,pre,left,right,comp,post,order⟩ := (evaluates_iff.mp ran).at_compare
  exact ⟨_,_,_,_,_,_,_,evaluates_iff.mpr pre,value_iff.mpr left,value_iff.mpr right,
    comp,evaluates_iff.mpr post,order⟩

def Execution (p : Fresh.Program) (events : List Event) (t : World) : Prop :=
  Evaluates p {} p.cmds events t

theorem execution_iff : Execution p events t ↔ Fresh.Completes p {} p.cmds events t :=
  evaluates_iff

theorem unique (a : Execution p events t) (b : Execution p other u) :
    events = other ∧ t = u :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem count (a : Execution p events t) : events.length = p.cmds.length :=
  Flow.Events.length (Flow.VM.execution_iff.mp a)

def Success (p : Fresh.Program) : Prop := ∃ events t, Execution p events t

theorem success_iff : Success p ↔ p.success :=
  ⟨fun ⟨_,_,run⟩ => ⟨_,_,execution_iff.mp run⟩,
   fun ⟨_,_,ok⟩ => ⟨_,_,execution_iff.mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Fresh.lexAll strict effective ts ∧
    Fresh.parse ts = some p ∧ p.cmds.any Cmd.assertion = true ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ Fresh.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,live,ok⟩
    exact ⟨_,_,lex,parsed,live,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,live,ok⟩
    exact ⟨_,_,lex,parsed,live,success_iff.mpr ok⟩

end JsProof.Test262.Classes.FreshFlow
