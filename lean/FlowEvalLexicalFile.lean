import FlowEvalLexicalSequence
import Test262EvalLexical

/-!
Complete lexical scripts, including both direct and indirect calls. A
premature query returns the checked error identity. Multiple calls share
a single store and expose their final state to subsequent instructions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalLexicalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store functions)
open EvalLexical (State Declaration Kind enter leave select)
variable {s t u : State} {caller strict direct flag : Bool} {v e : V}
  {d : Declaration} {name : String}
open EvalLexical (Body initializedState boundValue raw inner)
variable {text : Text} {site : EvalResult.Site} {out : EvalResult.Completion}
open EvalLexical (Request Called Premature Family)
open EvalStrictness (inherited ctor)
variable {q : Request} {family : Family}
open EvalLexical (Missing Observed)
variable {p : EvalLexical.Sequence}


open EvalLexical (lex parse check)
variable {src : String} {test : EvalLexical.Program}

def program (caller : Bool) : EvalLexical.Program → Code State (Option V)
  | .initial q => (noInit caller q).bind fun e => .done (some e)
  | .multiple p => (run caller p).bind fun _ => .done none

theorem query_iff {answer : Option V} :
    Trace (program caller (.initial q)) {} answer t ↔
      ∃ e, answer = some e ∧ Premature caller q e t := by
  rw [program,bind_iff]
  constructor
  · rintro ⟨e,s,hit,done⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp done
    exact ⟨_,rfl,noInit_iff.mp hit⟩
  · rintro ⟨e,rfl,ok⟩
    exact ⟨_,_,noInit_iff.mpr ok,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem series_iff {answer : Option V} :
    Trace (program caller (.multiple p)) {} answer t ↔ answer = none ∧ Observed caller p t := by
  rw [program,then_iff]
  constructor
  · rintro ⟨s,hit,done⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp done
    exact ⟨rfl,run_iff.mp hit⟩
  · rintro ⟨rfl,ok⟩
    exact ⟨_,run_iff.mpr ok,done_iff.mpr ⟨rfl,rfl⟩⟩

def Effects (caller : Bool) (test : EvalLexical.Program) :=
  ∃ answer t, Trace (program caller test) {} answer t

theorem effects_iff : Effects caller test ↔ EvalLexical.Effects caller test := by
  cases test with
  | initial q =>
    constructor
    · rintro ⟨answer,t,ran⟩
      obtain ⟨e,_,ok⟩ := query_iff.mp ran
      exact ⟨e,t,ok⟩
    · rintro ⟨e,t,ok⟩
      exact ⟨some e,t,query_iff.mpr ⟨e,rfl,ok⟩⟩
  | multiple p =>
    constructor
    · rintro ⟨answer,t,ran⟩
      exact ⟨t,(series_iff.mp ran).2⟩
    · rintro ⟨t,ok⟩
      exact ⟨none,t,series_iff.mpr ⟨rfl,ok⟩⟩

theorem check_iff (caller : Bool) (p : EvalLexical.Program) : check p = true ↔ Effects caller p :=
  (EvalLexical.check_iff caller p).trans effects_iff.symm

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_iff : Pass caller src ↔ EvalLexical.Pass caller src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl effects_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true :=
  EvalLexical.replay (pass_iff.mp ok)

theorem effects (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ EvalLexical.Read.script ts = some (p,[]) ∧
      ∀ mode, ∃ answer t, Trace (program mode p) {} answer t := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,EvalLexical.parse_iff.mp parsed,fun mode => (check_iff mode p).mp verified⟩

end JsProof.Test262.EvalLexicalComposition
