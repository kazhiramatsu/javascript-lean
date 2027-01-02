import FlowOrdinaryDynamicRun

/-!
The outer parser recovers the exact nested source and its directive.
The observed global and activation can be reused for every mode
selected by this source, without strengthening its strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OrdinaryDynamicComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique declare declare_eq)
open Objects (Object)
open Values (Text)
open GeneratorMeta (V key str ascii)
open FunctionAccess (Mode)
open LexicalDynamic (Frame Generated mapped freshRealm created)
open LexicalDynamicComposition (construct construct_eq generated generated_eq)
open EvalObject (put put_eq)
open OrdinaryDynamic (Report Site Scope assignment nameKey aliasKey required)
variable {A B : Type} {h t u : Object} {s : Site} {caller strict : Bool}
  {p : OrdinaryDynamic.Program} {r : Report} {aliasing : Bool}

open OrdinaryDynamic (lex read read_iff grammar check Recovered)

def Observed (strict : Bool) (p : OrdinaryDynamic.Program) :=
  Trace (run strict p) freshRealm (required strict p) (required strict p).global

theorem observed_iff : Observed strict p ↔ OrdinaryDynamic.Observed strict p :=
  run_iff.trans ⟨And.left,fun ok => ⟨ok,rfl⟩⟩

theorem check_iff (mode : p.mode.includes strict = true) : check p = true ↔ Observed strict p :=
  (OrdinaryDynamic.check_iff mode).trans observed_iff.symm

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ Observed strict p

theorem pass_iff {m src} : Pass m strict src ↔ OrdinaryDynamic.Pass m strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff mode).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true := OrdinaryDynamic.replay (pass_iff.mp ok)

theorem Pass.trace {m src} (ok : Pass m strict src) :
    ∃ ts l p, LexedWith lex strict src ts ∧ grammar ts = some (l,[]) ∧ Recovered l p ∧
      p.mode = m ∧ Observed strict p ∧
      ∀ b, m.includes b = true → Observed b p := by
  obtain ⟨mode,ts,p,tokens,parsed,valid⟩ := replay ok
  obtain ⟨l,outer,inner,rfl⟩ := read_iff.mp parsed
  exact ⟨ts,l,p,tokens,outer,OrdinaryDynamic.recovered inner,rfl,(check_iff mode).mp valid,
    fun _ yes => (check_iff yes).mp valid⟩

end JsProof.Test262.OrdinaryDynamicComposition
