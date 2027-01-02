import FlowAnnexCaptureRun
import Test262AnnexCapture

/-!
Three checks are recorded by the original program. The continuation result
also proves reusability for any finite number of calls from
the actual poststate while preserving that observation count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexCaptureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexCapture (Frame)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict : Bool} {x y z : Frame} {n i : Nat}
  {p : AnnexCapture.Program} {h : Home} {b : Block}


open AnnexCapture (lex parse check Effects Live)
def blank : Frame := ⟨0,.undef,{}⟩
def Observed (p : AnnexCapture.Program) := ∃ z, Trace (run p) blank () z

theorem observed_iff : Observed p ↔ ∃ z, AnnexCapture.Runs p z := exists_congr fun _ => run_iff

theorem check_iff : check p = true ↔ Observed p :=
  AnnexCapture.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexCapture.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexCapture.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem reuse (ran : Trace (run p) x () z) (count : Nat) :
    ∃ later, Trace (replayCalls p.home p.assigned p.block.result.value count) z () later ∧
      Live p.home later p.block.result.value (num p.assigned) (num p.assigned) ∧
      later.ref = z.ref ∧ later.cell = num p.assigned ∧ later.state.checked = 3 := by
  obtain ⟨_,_,_,observed⟩ := (run_iff.mp ran).observed
  obtain ⟨_,go⟩ := observed.final.repeat p.assigned count
  obtain ⟨live,stable,ref,checked⟩ := go.stable observed.final observed.cell
  exact ⟨_,calls_iff.mpr go,live,ref,stable,checked.trans observed.checked⟩

theorem observes {src : String} (ok : Pass strict src) :
    ∃ ts p z x a b, LexedWith lex strict src ts ∧ parse ts = some p ∧ Trace (run p) blank () z ∧
    Effects p x a b z ∧
    ∀ count, ∃ later, Trace (replayCalls p.home p.assigned p.block.result.value count) z () later ∧
      Live p.home later p.block.result.value (num p.assigned) (num p.assigned) ∧
      later.ref = z.ref ∧ later.cell = num p.assigned ∧ later.state.checked = 3 := by
  obtain ⟨_,ts,p,toks,parsed,z,ran⟩ := ok
  obtain ⟨x,a,b,observed⟩ := (run_iff.mp ran).observed
  exact ⟨ts,p,z,x,a,b,toks,parsed,ran,observed,reuse ran⟩

end JsProof.Test262.AnnexCaptureComposition
