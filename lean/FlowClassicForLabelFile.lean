import FlowClassicForLabelSeries

/-!
The source-level observations retain the inner-loop certificate
for arbitrary inputs, together with the executed outer sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForLabelComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models within within_iff execution_iff Execution)
open ClassicForLabel (Counter Transfer Target State jump discharge takeSingle takePair digit inner)
open ForOf (Exit)
variable {S : Type} {how : Transfer} {target : Target} {cut limit : Nat}
  {s t : ClassicForLabel.State}
open ClassicForLabel (Layout outer Job)
variable {j : Job} {layout : Layout} {jobs : List Job} {p : ClassicForLabel.Program}


open ClassicForLabel (lex parse check)
variable {strict : Bool} {src : String}

theorem check_iff : check p = true ↔ Observed p :=
  ClassicForLabel.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) := ∃ ts p,
  LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p ∧
    ∀ j ∈ p.first::p.rest, NestedSound j

theorem pass_iff : Pass strict src ↔ ClassicForLabel.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr observed_iff (forall_congr' fun _ => imp_congr Iff.rfl nested_iff)))

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok,
    fun item _ => nested_iff.mpr (ClassicForLabel.nested_sound item)⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicForLabel.replay (pass_iff.mp h)

end JsProof.Test262.ClassicForLabelComposition
