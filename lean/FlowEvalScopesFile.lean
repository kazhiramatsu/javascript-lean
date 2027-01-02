import FlowEvalScopesHeritage
import Test262EvalScopes

/-!
Retain the initial realm and mode mask of the source fragment.
Each successful trace has the exact final state of the corresponding
lookup, receiver or heritage evaluation. The primitive scope actions
also compose on arbitrary states.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalScopesComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str flag)
open Objects.Compound
open EvalScopes (State context evaluator)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : State} {caller direct strict : Bool} {text : Text}
  {v : V} {name : String}
open EvalScopes (Query Route)
variable {kind : Route} {q : Query}
open EvalScopes (Source LabelTest labelled literal assertion testcase)
variable {p : LabelTest}


open FunctionAccess (Mode)
open EvalScopes (lex read check)
variable {m : Mode} {src : String}

def initial : EvalScopes.Script → State
  | .labelled p => labelled p
  | .receiver p => p.initial
  | .inherited _ => emptyHeritage

def execute (caller : Bool) : EvalScopes.Script → Code State Unit
  | .labelled p => lookupRun caller p
  | .receiver p => receiverTest caller p
  | .inherited p => heritage caller p

theorem execute_eq (caller : Bool) (script : EvalScopes.Script) :
    store (execute caller script) (initial script) = EvalScopes.execute caller script := by
  cases script with
  | labelled => exact lookupRun_eq ..
  | receiver => exact receiverTest_eq ..
  | inherited => exact heritage_eq ..

theorem execute_iff {test : EvalScopes.Script} :
    Trace (execute caller test) (initial test) () t ↔ EvalScopes.Effects caller test t := by
  rw [Trace,store_trace,execute_eq,EvalScopes.execute_iff]

def Observed (caller : Bool) (test : EvalScopes.Script) :=
  ∃ t, Trace (execute caller test) (initial test) () t

theorem observed_iff (caller : Bool) (test : EvalScopes.Script) :
    Observed caller test ↔ EvalScopes.Observed caller test :=
  exists_congr fun _ => execute_iff

theorem check_iff (p : EvalScopes.Program) :
    check p = true ↔ ∀ caller, p.mode.includes caller = true → Observed caller p.test := by
  rw [EvalScopes.check_iff]
  exact forall_congr' fun caller => imp_congr_right fun _ => (observed_iff caller p.test).symm

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass_iff : Pass m strict src ↔ EvalScopes.Pass m strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun caller => imp_congr_right fun _ => observed_iff caller _

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := EvalScopes.read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true :=
  EvalScopes.replay (pass_iff.mp ok)

theorem effects (ok : Pass m strict src) :
    ∃ ts test t, LexedWith lex strict src ts ∧ EvalScopes.Read.grammar ts = some (test,[]) ∧
      EvalScopes.Read.required test = m ∧ Trace (execute strict test) (initial test) () t ∧
      EvalScopes.execute strict test = some t ∧ EvalScopes.Effects strict test t := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨outer,admitted,_⟩ := EvalScopes.read_iff.mp parsed
  obtain ⟨t,run⟩ := result _ mode
  have eff := execute_iff.mp run
  exact ⟨_,_,_,tokens,outer,admitted,run,EvalScopes.execute_iff.mpr eff,eff⟩

end JsProof.Test262.EvalScopesComposition
