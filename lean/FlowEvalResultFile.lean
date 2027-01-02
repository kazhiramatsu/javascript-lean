import FlowEvalResultSequence
import Test262EvalResult

/-!
One trace from the initial state yields every actual operand,
observation and the exact final state. The nonempty requirement is
retained. The count follows from the trace rather than a separate
test-provided list. An unavailable string compiler only affects
strings in the PerformEval model. Host runtime permissions remain
a separate condition for replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalResultComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Slot State Control Site)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {strings caller strict del : Bool} {x : Slot}
  {v w : V} {c : EvalResult.Completion}


open EvalResult (Observation Command lex parse check both count)
variable {p : EvalResult.Program} {os : List Observation} {src : String}

def run (p : EvalResult.Program) (caller : Bool) :=
  (prepare p.commands).bind fun _ => execute p.canCompile caller p.commands

theorem run_iff :
    Trace (run p caller) {} os t ↔ p.run caller = some (os,t) := by
  rw [run,then_iff,EvalResult.run_iff]
  exact exists_congr fun _ => and_congr prepare_iff sequence_iff

def Observed (caller : Bool) (p : EvalResult.Program) (os : List Observation) (t : State) :=
  Trace (run p caller) {} os t ∧ 0 < os.length

theorem observed_iff : Observed caller p os t ↔ EvalResult.Observed caller p os t := by
  rw [Observed,run_iff,EvalResult.run_iff]
  constructor
  · rintro ⟨⟨_,init,steps⟩,nonempty⟩
    exact ⟨⟨_,init,steps⟩,steps.counted,nonempty⟩
  · exact fun h => ⟨h.setup,h.positive⟩

theorem check_iff : check caller p = true ↔ ∃ os t, Observed caller p os t :=
  EvalResult.check_iff.trans (exists_congr fun _ => exists_congr fun _ => observed_iff.symm)

theorem both_iff (p : EvalResult.Program) :
    both p = true ↔ ∀ strict, ∃ os t, Observed strict p os t := by
  rw [both,Bool.and_eq_true,check_iff,check_iff]
  constructor
  · intro verified strict
    cases strict
    · exact verified.1
    · exact verified.2
  · intro h
    exact ⟨h false,h true⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p os t, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p os t

theorem pass_iff : Pass strict src ↔ EvalResult.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : both p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨os,t,observed⟩ := (both_iff p).mp ok strict
  exact ⟨ts,p,os,t,lexedWith lex bind comment tokens strict,parsed,observed⟩

theorem replay (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check strict p = true :=
  EvalResult.replay (pass_iff.mp ok)

theorem effects (ok : Pass strict src) :
    ∃ ts p os t, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Trace (run p strict) {} os t ∧ os.length = count p.commands ∧ 0 < os.length ∧
      ∀ o ∈ os, ∃ command before after, Command.test command ∈ p.commands ∧
        Trace (probe p.canCompile strict command) before o after := by
  obtain ⟨ts,p,os,t,tokens,parsed,witness⟩ := ok
  have old := observed_iff.mp witness
  obtain ⟨_,_,executed⟩ := old.setup
  refine ⟨_,_,_,_,tokens,parsed,witness.1,old.countExact,witness.2,?_⟩
  intro o mem
  obtain ⟨_,_,_,seen,step⟩ := executed.effect mem
  exact ⟨_,_,_,seen,probe_iff.mpr step⟩

theorem closed_gate (ok : Observed caller p os t)
    (gate : p.canCompile = false) {o : Observation} (seen : o ∈ os) :
    o.actual = o.argument :=
  EvalResult.closed_gate (observed_iff.mp ok) gate seen

end JsProof.Test262.EvalResultComposition
