import FlowClassHomeScript
import Test262StringMethodRealm

/-! Cross-realm scripts use a different parser and the same schedule. The observed error constructor is read from the heap where the error was allocated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethodRealm.HomeFlow
open StringMethod.HomeFlow (Complete complete_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringMethodRealm.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringMethodRealm.HomeFlow
