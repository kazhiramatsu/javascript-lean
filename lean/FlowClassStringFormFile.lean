import FlowClassStringSeries
import Test262StringForm

/-! The form library uses the standard conversion methods and
    unbranded object fallback. All five methods use the same compiler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringScripts.StringFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
variable {M : Type} {lib : Library M} {m : Flow.StringPlan.Methods State}

abbrev FormPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    StringForm.parse ts = some p ∧ Complete plain StringForm.library p

theorem form_iff {strict effective} :
    FormPass strict effective ↔ StringForm.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,(complete_iff plain_models).mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,(complete_iff plain_models).mpr w⟩⟩

end JsProof.Test262.StringScripts.StringFlow
