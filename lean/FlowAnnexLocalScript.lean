import FlowAnnexLocalRun
import Test262AnnexLocal

/-!
The closed reader fixes the host mode. Code for declarations and
calls runs on the previously defined terminal machine. In the host
case the fully recovered argument and two errors share a single store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


open AnnexLocal (lex parse checkKind readProgram secondScript lasting)
variable {p : AnnexLocal.Program} {src : String}

def Verified (flag : Bool) (p : AnnexLocal.Program) :=
  flag = p.topic.host ∧ ∃ t, Trace (run p.topic) blank p.wanted t

theorem verified_iff : Verified flag p ↔ AnnexLocal.Verified flag p :=
  and_congr_right fun _ => observed_iff

theorem check_iff : checkKind flag p = true ↔ Verified flag p :=
  AnnexLocal.check_iff.trans verified_iff.symm

def Pass (flag strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Verified flag p

theorem pass_iff : Pass flag strict src ↔ AnnexLocal.Pass flag strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => verified_iff

theorem pass_sloppy {raw header body : String} {ts p flag}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkKind flag p = true) : Pass flag false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay (ok : Pass flag strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ checkKind flag p = true :=
  AnnexLocal.replay (pass_iff.mp ok)

theorem no_strict (src : String) (flag : Bool) : ¬ Pass flag true src := fun h => nomatch h.1

theorem observes (ok : Pass flag strict src) :
    ∃ ts p t, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      flag = p.topic.host ∧ Trace (run p.topic) blank p.wanted t ∧
      p.topic.model.readings = p.expected.map Literal.value ∧
      p.topic.model.errors = (if flag then [.syntax,.reference] else []) := by
  obtain ⟨_,ts,p,toks,parsed,kind,t,ran⟩ := ok
  have eq := (observed_iff.mp ⟨_,ran⟩).2
  exact ⟨ts,p,t,toks,AnnexLocal.consumed parsed,kind,ran,
    congrArg AnnexLocal.Output.readings eq,by rw [kind,eq];rfl⟩

theorem host (ok : Pass true strict src) :
    ∃ ts raw, LexedWith lex strict src ts ∧
      readProgram ts = some (⟨.collision raw,[]⟩,[]) ∧
      AnnexConflict.Decoded secondScript [raw] () ∧
      Trace (hostScript raw) fresh [.syntax,.reference] lasting := by
  obtain ⟨_,ts,⟨topic,expected⟩,toks,parsed,kind,last,ran⟩ := ok
  cases topic <;> try cases kind
  rename_i raw
  obtain ⟨_,_,started,eq,_⟩ := errors_iff.mp ran
  have none : expected = [] := by cases expected <;> first | rfl | cases eq
  subst expected
  have text := (script_iff.mp started).1
  exact ⟨_,_,toks,AnnexLocal.consumed parsed,AnnexLocal.recovered text,script_iff.mpr ⟨text,rfl,rfl⟩⟩

end JsProof.Test262.AnnexLocalComposition
