import FlowLexicalShadowBlocks
import Test262LexicalShadow

/-!
For loop shadowing uses two tests, including the final false test.
Sibling declarations use a fresh local and preserve the parent address.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalShadowComposition
open Flow.Linear
open GeneratorMeta (V key num)
open AnnexEvalComposition (Trace)
open ClassicForCells (Cell)
open ForOf.Lexical (Atom Answer)
open LexicalShadow (accepted visit entry saved updated global)
variable {plan : LexicalShadow.Plan} {c : Cell} {v : Atom}
open LexicalShadow (Blocks Lane)
variable {b : Blocks} {p : LexicalShadow.Program}


open LexicalShadow (lex parse check)
variable {strict : Bool} {src : String}


def Observed : LexicalShadow.Program → Prop
  | .loop p => Finished p
  | .blocks b => BlocksDone b

theorem observed_iff : Observed p ↔ LexicalShadow.Observed p := by
  cases p with
  | loop => exact finished_iff
  | blocks => exact blocks_iff

theorem values (h : Finished plan) :
    plan.inside.first = plan.x.inner ∧ plan.inside.second = plan.y.inner ∧
    plan.outside.first = plan.x.outer ∧ plan.outside.second = plan.y.outer :=
  LexicalShadow.restored_values (finished_iff.mp h)

theorem check_iff : check p = true ↔ Observed p := LexicalShadow.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ LexicalShadow.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  LexicalShadow.replay (pass_iff.mp h)

end JsProof.Test262.LexicalShadowComposition
