import FlowDataViewAccessProbe

/-!
A getter descriptor, bare call, inherited access, and metadata probe
have distinct executions. The existing lexer cuts and helper flag are
unchanged. The shared brand branch preserves its full statement log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewAccessComposition
open Values Objects Objects.DataViews DataViewAccess
open TypedArrayBrands (V)
open PropertyComposition (Invocation)
open Flow (Runs)
variable {g : Getter} {bare : Bool} {expected : DataViews.Error}
  {h t : Heap Unit} {observer : Calls Unit} {sys : Flow.System (Heap Unit) Invocation Unit}
  {claims : Claims} {text : Values.Text} {target : DataViewBrand.Target}
  {p : DataViewAccess.Program} {strict helper : Bool}


def Binding : DataViewBrand.Target → Prop
  | .method op => DataViewTable.signature op ∈ Properties.standard "DataView"
  | .getter g => Extracts g

theorem binding_iff : Binding target ↔ Bound target := by
  cases target with
  | method => exact Iff.rfl
  | getter => exact extracts_iff

def File : DataViewAccess.Program → Prop
  | .rejected g bare expected => Rejection g bare expected
  | .shared p => ∃ events last, DataViewBrandComposition.File p events last
  | .inspect g setter ty => Inspection g setter ty
  | .metadata target prop c => Binding target ∧
      PropertyComposition.Universal [signature target] (c.statement target prop)
  | .tag text c => Tag text c

theorem file_iff : File p ↔ Passed p := by
  cases p with
  | rejected => exact rejection_iff
  | shared => exact exists_congr fun _ => exists_congr fun _ => DataViewBrandComposition.file_iff
  | inspect => exact inspection_iff
  | metadata => exact and_congr binding_iff PropertyComposition.normal_iff
  | tag => exact tag_iff

theorem check_iff : check p = true ↔ File p := passed_iff.trans file_iff.symm

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.helper = helper ∧ File p

theorem pass_iff {effective : String} : Pass helper strict effective ↔
    DataViewAccess.Pass helper strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : DataViewAccess.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.helper = helper) (ok : check program = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,uses,check_iff.mp ok⟩

end JsProof.Test262.DataViewAccessComposition
