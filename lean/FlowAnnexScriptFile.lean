import FlowAnnexScriptPolicies
import Test262AnnexScript

/-!
The source determines whether a publication can be terminal.
Both flags validate the standard undefined completion. The terminal
diagnostic also exposes an incompatible completion under the alternative
publication rule, with the same successful observations and final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexScriptComposition
open Objects Flow.Linear AnnexScript
open AnnexEval (State Home V Form Block Command Slot Name Outcome)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff step step_iff series)
variable {home : Home} {cs xs ys : AnnexEval.Code} {prior value : Option V} {policy : Policy}
  {s t u : State} {strict flag : Bool} {p : AnnexScript.Program}


def Verified (flag : Bool) (p : AnnexScript.Program) :=
  Selected flag p ∧ ∃ t, Trace (execute standard p) {} (some .undef) t

theorem verified_iff : Verified flag p ↔ AnnexScript.Verified flag p :=
  and_congr_right fun _ => exists_congr fun _ => execute_iff

theorem check_iff : checkKind flag p = true ↔ Verified flag p :=
  AnnexScript.check_iff.trans verified_iff.symm

def Pass (flag strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Verified flag p

theorem pass_iff {src : String} : Pass flag strict src ↔ AnnexScript.Pass flag strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => verified_iff

theorem pass_sloppy {raw header body : String} {ts p flag}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkKind flag p = true) : Pass flag false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass flag strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      checkKind flag p = true :=
  AnnexScript.replay (pass_iff.mp ok)

theorem no_strict (src : String) (flag : Bool) : ¬ Pass flag true src := fun h => nomatch h.1

theorem observes {src : String} (ok : Pass flag strict src) :
    ∃ ts p s t body z, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Stages standard p s t body (some .undef,z) ∧ z.checked = p.count ∧
      0 < p.count ∧ (final p.body).atCell p.home body.2 ∧
      z.globals = body.2.globals ∧ (p.slot.isSome = true → z.locals = {}) := by
  obtain ⟨_,ts,p,lexed,read,⟨valid,_⟩,z,run⟩ := ok
  obtain ⟨_,_,_,steps⟩ := execute_stages.mp run
  have done := stages_iff.mp steps
  obtain ⟨n,cell⟩ := done.observed valid
  exact ⟨_,_,_,_,_,_,lexed,read,steps,n,(valid_iff.mp valid).2.1,cell,
    done.environment.1,done.environment.2.2.2⟩

theorem unaffected {src : String} (ok : Pass false strict src) :
    ∃ ts p z, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Trace (execute standard p) {} (some .undef) z ∧
      Trace (execute published p) {} (some .undef) z := by
  obtain ⟨_,ts,p,lexed,read,⟨_,clear,_⟩,z,done⟩ := ok
  exact ⟨_,_,_,lexed,read,done,agreement done clear⟩

theorem sensitive {src : String} (ok : Pass true strict src) :
    ∃ ts p z i v, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Trace (execute standard p) {} (some .undef) z ∧ Escapes p z i v ∧
      (∀ t, ¬Trace (execute published p) {} (some .undef) t) ∧ z.checked = p.count := by
  obtain ⟨_,ts,p,lexed,read,⟨valid,last,directBody⟩,z,done⟩ := ok
  obtain ⟨_,_,_,stages⟩ := execute_stages.mp done
  obtain ⟨_,_,alt⟩ := diagnosis done valid last (directBody rfl)
  exact ⟨_,_,_,_,_,lexed,read,done,alt,fun _ => distinct alt,
    ((stages_iff.mp stages).observed valid).1⟩

end JsProof.Test262.AnnexScriptComposition
