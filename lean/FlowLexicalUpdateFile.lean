import FlowLexicalUpdateControl
import Test262LexicalUpdate

/-!
The checked assertion reconstructs control flow through the callback,
its exact throw site, cleanup and preservation of unrelated bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open LexicalInit (Site Store Chain)
open LexicalInitComposition (access access_eq reserve install install_eq)
open ForOf.Lexical (Atom num)
open LexicalUpdate (active numeric Computes)
variable {i : Site} {env : Chain} {s t : Store}
open LexicalUpdate (slots array current initialValue iterator noCall Counts totals)
open ForOf.Sparse (realm)
variable {a b c : Nat} {iterate : Bool} {counts : Counts}
variable {p : LexicalUpdate.Program}


open LexicalUpdate (lex parse check)
variable {strict : Bool} {src : String}


def Observed (p : LexicalUpdate.Program) :=
  p.reaches = true ∧ ∀ strict i env s, Observation p strict i env s

theorem observed_iff : Observed p ↔ LexicalUpdate.Observed p :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => observation_iff)

theorem check_iff : check p = true ↔ Observed p := LexicalUpdate.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ LexicalUpdate.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  LexicalUpdate.replay (pass_iff.mp h)

end JsProof.Test262.LexicalUpdateComposition
