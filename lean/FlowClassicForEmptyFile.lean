import FlowClassicForEmptyResult

/-!
A direct eval must decode its entire inner Script. The bound location
holds the concrete final counter and the caller observes its own cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForEmptyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff Simulation)
open ClassicForEmpty (Site Store Rules selected last projection location caller)
open ForOf (Exit Scalar Fault)
variable {site : Site} {s t : Store} {v : Scalar} {strict : Bool}
  {p : ClassicForEmpty.Program} {kind : ClassicForEmpty.Context}


open ClassicForEmpty (lex Decoded check)
variable {src : String}

theorem check_iff (kind strict) : check p = true ↔ Observed kind strict p :=
  (ClassicForEmpty.check_iff kind strict).trans observed_iff.symm

def Pass (kind : ClassicForEmpty.Context) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ ClassicForEmpty.read kind ts = some p ∧
    (kind = .nested → Decoded ts p) ∧ Observed kind strict p

theorem pass_iff : Pass kind strict src ↔ ClassicForEmpty.Pass kind strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl observed_iff))

theorem pass_both {kind} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : ClassicForEmpty.read kind ts = some p)
    (ok : check p = true) (strict : Bool) : Pass kind strict (script strict raw) :=
  pass_iff.mpr (ClassicForEmpty.pass_both bind comment tokens parsed ok strict)

theorem replay (ok : Pass kind strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ ClassicForEmpty.read kind ts = some p ∧ check p = true :=
  ClassicForEmpty.replay (pass_iff.mp ok)

theorem eval_result (ok : Pass .nested strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ Decoded ts p ∧
      (Result (location .nested strict p) .edition16 p.limit).exit.finish = .normal (some .undef) ∧
      p.expected.datum = .undef ∧ CounterView .nested strict p := by
  obtain ⟨ts,p,toks,_,inner,m⟩ := ok
  exact ⟨ts,p,toks,inner rfl,m.final,((Harness.same_iff _ _).mp m.matched).symm,m.view⟩

end JsProof.Test262.ClassicForEmptyComposition
