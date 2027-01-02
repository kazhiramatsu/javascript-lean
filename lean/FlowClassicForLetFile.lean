import FlowClassicForLetCold
import Test262ClassicForLet

/-!
Separate non-strict identifier heads from empty loops with automatic
semicolon insertion. Neither syntax licenses strict acceptance here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Answer globals)
open ClassicForLet (Head Block next endOf)
open ClassicForDeep (Cell)
open ClassicForDeepComposition (put put_iff)
variable {s t : Scalar} {e : Head} {b : Block} {bs cs : List Block}


open ClassicForLet (lex parse check)
variable {strict : Bool} {src : String}

variable {p : ClassicForLet.Program}

def Observed : ClassicForLet.Program → Prop
  | .named bs => Trace (run bs) .undef () (ClassicForLet.finalValue .undef bs)
  | .asi form trailing => Cold form trailing

theorem observed_iff : Observed p ↔ ClassicForLet.Observed p := by
  cases p with
  | named bs =>
    rw [Observed,run_iff]
    constructor
    · exact ClassicForLet.Observed.named
    · intro h;cases h with | named tr => exact tr
  | asi form trailing =>
    rw [Observed,follows_iff]
    constructor
    · intro tr
      exact .asi (fun body s => (execution_iff (cold_model form body)).mp (skipped ..)) tr
    · intro h;cases h with | asi _ tr => exact tr

theorem check_iff : check p = true ↔ Observed p := ClassicForLet.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ ClassicForLet.Pass strict src :=
  and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff))

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicForLet.replay (pass_iff.mp h)

theorem no_strict (src : String) : ¬Pass true src := fun h => nomatch h.1

end JsProof.Test262.ClassicForLetComposition
