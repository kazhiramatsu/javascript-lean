import FlowDataViewHelpersProbe

/-!
The original choice of helper determines which operations are available.
Construction, detachment and descriptor probing share the same setup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewHelpersComposition
open Objects Objects.DataViews DataViewHelpers Flow.Linear
open DataViewFlow (Trace)
open DataViewDirectComposition (arguments arguments_iff counted converted reserve reserved)
open DataViewBytesComposition (index)
variable {p : DataViewHelpers.Program} {s : Setup} {r : DataViewHelpers.Result} {c : Counter} {q : Shape}
    {a b : Object} {h post : Heap Unit} {observer : Calls Unit} {helper : Helper} {strict : Bool}


def File : DataViewHelpers.Program → Prop
  | .test expected s => Checked ∧ expected = true ∧ ∃ r, CreatedBy s r
  | .count c => Count c
  | .probe p => ∃ r a b, VerifiedBy p r a b

theorem file_iff : File p ↔ Passed p := by
  cases p with
  | test => exact and_congr checked_iff (and_congr Iff.rfl (exists_congr fun _ => created_iff))
  | count => exact count_iff
  | probe => exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      verified_iff

theorem check_iff : check p = true ↔ File p := passed_iff.trans file_iff.symm

def Pass (helper : Helper) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.helper = helper ∧ File p

theorem pass_iff {effective : String} :
    Pass helper strict effective ↔ DataViewHelpers.Pass helper strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : DataViewHelpers.Program} {helper : Helper}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.helper = helper) (ok : check program = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,uses,check_iff.mp ok⟩

end JsProof.Test262.DataViewHelpersComposition
