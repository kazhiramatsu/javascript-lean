import FlowClassicForCellsEvalHistory
import Test262ClassicForCellsEval

/-!
The Script's direct eval reuses global var bindings only in sloppy
mode. The observed trace includes its earlier captures and final reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForCellsEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForCellsEval renaming State → World
open ClassicForCellsEval (Plan Triple Event start result global)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ClassicForCells (Site flag)
open ForOf (Scalar Exit Fault)
open ForOf.Lexical (Answer Atom)
variable {plan : Plan} {s t : World} {r : ClassicFor.Final World} {n : Nat}


open ClassicForCellsEval (lex parse check)
variable {strict : Bool} {src : String}

variable {p : ClassicForCellsEval.Program}

def Observed (p : ClassicForCellsEval.Program) : Prop :=
  Trace (observe p.plan p.final) {}
    (((result p.plan).phase,(result p.plan).exit),p.expected.map some)
    (ClassicForCellsEval.restore p.plan p.final)

theorem observed_iff : Observed p ↔ ClassicForCellsEval.Observed p := by
  rw [Observed,observe_iff]
  constructor
  · intro matchesExpected
    have trace : Trace (finishAt (machine p.plan) [] 2) ClassicForCellsEval.start
        ((result p.plan).phase,(result p.plan).exit) (result p.plan).state :=
      trace_iff.mpr (run_eq p.plan)
    exact ⟨launched.mp (finish_iff.mp trace),ClassicForCellsEval.addresses _,
      ClassicForCellsEval.late _ _,matchesExpected⟩
  · exact fun h => h.matched

theorem check_iff : check p = true ↔ Observed p := ClassicForCellsEval.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ ClassicForCellsEval.Pass strict src :=
  and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff))

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicForCellsEval.replay (pass_iff.mp h)

theorem no_strict (src : String) : ¬Pass true src := fun h => nomatch h.1

end JsProof.Test262.ClassicForCellsEvalComposition
