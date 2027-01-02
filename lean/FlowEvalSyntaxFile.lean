import FlowEvalSyntaxSequence
import Test262EvalSyntax

/-!
Full source binding and equivalence for the syntax error profile.
The outer script controls whether the direct eval inherits strictness.
All supported candidates fail before body execution in both modes, so
the actual state and event sequence are independent of that choice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalSyntaxComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalSyntax (State Shell Counter Event Candidate)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {caller : Bool} {e : Event} {k : Counter} {p : EvalSyntax.Task}
  {prog : EvalSyntax.Program} {tasks xs ys : List EvalSyntax.Task} {es : List Event}


variable {src : String}
open EvalSyntax (lex parse)

def Observed (p : EvalSyntax.Program) :=
  ∃ events t, Trace (execute p) {} events t ∧ 0 < events.length

theorem observed_iff (caller : Bool) : Observed prog ↔ EvalSyntax.Observed caller prog := by
  constructor
  · rintro ⟨events,t,trace,positive⟩
    have seq := (execution_iff caller).mp trace
    exact ⟨_,_,seq,seq.counted,positive,seq.distinct⟩
  · rintro ⟨_,_,seq,_,positive,_⟩
    exact ⟨_,_,(execution_iff caller).mpr seq,positive⟩

theorem check_iff (p : EvalSyntax.Program) : EvalSyntax.check p = true ↔ Observed p :=
  (EvalSyntax.check_iff false p).trans (observed_iff false).symm

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass caller src ↔ EvalSyntax.Pass caller src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff caller

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : EvalSyntax.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ EvalSyntax.check p = true :=
  EvalSyntax.replay (pass_iff.mp ok)

theorem results (ok : Pass caller src) :
    ∃ ts p es t, LexedWith lex caller src ts ∧ parse ts = some p ∧
      Trace (execute p) {} es t ∧ EvalSyntax.run p.start p.tasks = some (es,t) ∧
      es.length = p.tasks.length ∧ 0 < es.length ∧ es.Pairwise (fun a b => a.error ≠ b.error) ∧
      ∀ e ∈ es, ∃ task before after, task ∈ p.tasks ∧ Trace (step task) before e after ∧
        EvalSyntax.Checked caller before task e after := by
  obtain ⟨ts,p,tokens,parsed,es,t,trace,positive⟩ := ok
  have seq := (execution_iff caller).mp trace
  refine ⟨_,_,_,_,tokens,parsed,trace,(EvalSyntax.run_iff caller).mpr seq,
    seq.counted,positive,seq.distinct,?_⟩
  intro e seen
  obtain ⟨task,before,after,member,hit⟩ := seq.checked seen
  exact ⟨_,_,_,member,(step_iff caller).mpr hit,hit⟩

end JsProof.Test262.EvalSyntaxComposition
