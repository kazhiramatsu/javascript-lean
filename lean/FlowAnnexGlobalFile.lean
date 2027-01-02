import FlowAnnexGlobalRun
import Test262AnnexGlobal

/-!
For a multi-Script host, the final check supplies an unambiguous true.
The direct Script is a separate diagnostic because publication can
leave a distinct final value. Both modes keep the same heap trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexGlobalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexProperty (Initial self view expectation afterProbe)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u z out : State} {v : V} {strict flag undo : Bool}
  {d : Flags} {b : Block} {k : Initial}


open AnnexGlobal (lex parse checkKind aliasVar HostScripts Straight Effects reported truth fn)
variable {p : AnnexGlobal.Program} {src : String}

def Accepted (flag : Bool) (p : AnnexGlobal.Program) :=
  p.initial.prior = !flag ∧ ∃ out, Trace (execute p) {} () out

theorem accepted_iff : Accepted flag p ↔ AnnexGlobal.Accepted flag p :=
  and_congr_right fun _ => exists_congr fun _ => execute_iff

theorem check_iff : checkKind flag p = true ↔ Accepted flag p :=
  AnnexGlobal.check_iff.trans accepted_iff.symm

def Pass (completion strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Accepted completion p

theorem pass_iff : Pass flag strict src ↔ AnnexGlobal.Pass flag strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => accepted_iff

theorem pass_sloppy {raw header body : String} {ts p flag}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkKind flag p = true) : Pass flag false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay (ok : Pass flag strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ checkKind flag p = true :=
  AnnexGlobal.replay (pass_iff.mp ok)

theorem no_strict (src : String) (flag : Bool) : ¬ Pass flag true src := fun h => nomatch h.1

theorem host (ok : Pass false strict src) :
    ∃ ts rest p s t u v z, LexedWith lex strict src ts ∧ aliasVar ts = some rest ∧
      parse ts = some p ∧ HostScripts rest p ∧ Stages p s t u v z ∧ Effects p s t u v z ∧
      ∀ payload, reported p.initial p.block.form payload = truth := by
  obtain ⟨_,ts,p,toks,parsed,mode,_,exec⟩ := ok
  obtain ⟨_,_,_,_,steps⟩ := execute_stages.mp exec
  obtain ⟨rest,first,direct | chain⟩ := AnnexGlobal.parsed parsed
  · rw [direct.1] at mode
    cases mode
  · exact ⟨_,_,_,_,_,_,_,_,toks,first,parsed,chain,steps,
      (stages_iff.mp steps).effects,AnnexGlobal.insensitive mode _⟩

theorem completion (ok : Pass true strict src) :
    ∃ ts rest p s t u v z, LexedWith lex strict src ts ∧ aliasVar ts = some rest ∧
      parse ts = some p ∧ Straight rest p ∧ Stages p s t u v z ∧ Effects p s t u v z ∧
      AnnexEval.get z .global .f = some fn ∧ reported p.initial p.block.form (some fn) = fn ∧
      reported p.initial p.block.form (some fn) ≠ reported p.initial p.block.form none := by
  obtain ⟨_,ts,p,toks,parsed,mode,_,exec⟩ := ok
  obtain ⟨_,_,_,_,steps⟩ := execute_stages.mp exec
  obtain ⟨rest,first,direct | chain⟩ := AnnexGlobal.parsed parsed
  · have effects := (stages_iff.mp steps).effects
    exact ⟨_,_,_,_,_,_,_,_,toks,first,parsed,direct,steps,effects,effects.fresh direct.1⟩
  · obtain ⟨_,_,eq,existing,_⟩ := chain
    rw [eq,existing] at mode
    cases mode

end JsProof.Test262.AnnexGlobalComposition
