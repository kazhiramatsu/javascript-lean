import FlowClassicForContinueSeries
import Test262ClassicForContinue

/-!
Run every probe block with a fresh loop state in either mode. Empty
input is excluded even though the empty series itself can complete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForContinueComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff within within_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Closure num)
open ClassicForContinue (Index Callback digits)
open Values (Datum)
variable {s t : World}
open ClassicForContinue (Mode labels outer outcome pushed odd)
open ClassicForContinue (Trial Verified)
variable {q : Trial} {p : ClassicForContinue.Program}


open ClassicForContinue (lex parse check)
variable {strict : Bool} {src : String}

def Observed (p : ClassicForContinue.Program) : Prop :=
  p ≠ [] ∧ Trace (Flow.Series.compile trial p) () () ()

theorem observed_iff : Observed p ↔ ClassicForContinue.Observed p := by
  rw [Observed,Trace,Query.trace,Query.every trial_iff,Values.checked_all]
  exact and_congr Iff.rfl (forall_congr' fun q =>
    imp_congr Iff.rfl ClassicForContinue.check_trial_iff)

theorem check_iff : check p = true ↔ Observed p := ClassicForContinue.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ ClassicForContinue.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicForContinue.replay (pass_iff.mp h)

end JsProof.Test262.ClassicForContinueComposition
