import FlowClassicForUpdateSeries

/-!
A single VM trace supplies the final numeric guarantees, even though
its source-level predicate does not assume a precomputed history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff within within_iff)
open ClassicForUpdate (Event Head Test Body Update Cycle Op Relation)
open ForOf (Exit Scalar Fault)
open ClassicForUpdate (Exact fits Sound Goal Job normal budget)
variable {s t : Memory} {j : Job} {r : ClassicFor.Final Memory}
open ClassicForUpdate (Prelude finalChecks)
variable {p : ClassicForUpdate.Program} {strict : Bool}


open ClassicForUpdate (lex parse check)
variable {src : String}

theorem exact_numbers (h : Trace (run p) {} () t) :
    Exact t.i ∧ Exact t.j ∧ ∀ e ∈ t.events, Sound e :=
  (series_iff.mp (run_iff.mp h).1).exact

theorem check_iff : check p = true ↔ Observed p := ClassicForUpdate.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Ready p.start strict ∧ Observed p

theorem pass_iff : Pass strict src ↔ ClassicForUpdate.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr ready_iff observed_iff))

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,ready_iff.mpr (ClassicForUpdate.ready ..),
    check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicForUpdate.replay (pass_iff.mp h)

end JsProof.Test262.ClassicForUpdateComposition
