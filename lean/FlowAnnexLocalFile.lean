import FlowAnnexLocalContrast

/-!
Separate source-bound derivations for the ordinary group, nested
divergence and duplicate-declaration diagnostic. Only the first group
and the host collision are positive profiles.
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


open AnnexLocal (lex parse readProgram)
open AnnexLocal.Contrast (ordinary divergence diagnostic)
variable {src : String}

def Diverges (src : String) :=
  Pass false false src ∧ ∃ ts p a b, LexedWith lex false src ts ∧
    readProgram ts = some (p,[]) ∧ p.topic = .enclosed a b ∧
    p.expected.map Literal.value = [num a] ∧ differs a b

def Diagnosed (src : String) :=
  Pass false false src ∧ ∃ ts p selection, LexedWith lex false src ts ∧
    readProgram ts = some (p,[]) ∧ p.topic = .duplicate selection ∧ p.expected = [] ∧
    splitAlias selection

theorem diverges_iff : Diverges src ↔ AnnexLocal.Contrast.Diverges src :=
  and_congr pass_iff (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => differs_iff)

theorem diagnosed_iff : Diagnosed src ↔ AnnexLocal.Contrast.Diagnosed src :=
  and_congr pass_iff (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => split_iff)

theorem ordinary_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : ordinary p = true) : Pass false false (script false raw) := by
  rw [ordinary,Bool.and_eq_true] at ok
  exact pass_sloppy bind comment tokens parsed ok.1

theorem divergent {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : divergence p = true) : Diverges (script false raw) :=
  diverges_iff.mpr (AnnexLocal.Contrast.divergent bind comment tokens parsed ok)

theorem diagnosed {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : diagnostic p = true) : Diagnosed (script false raw) :=
  diagnosed_iff.mpr (AnnexLocal.Contrast.diagnosed bind comment tokens parsed ok)

end JsProof.Test262.AnnexLocalComposition
