import FlowCallbackFile
import Test262CallbackBranch
import Test262Accessor

/-!
The branching and accessor profiles have distinct readers and source
requirements. Both compile to the callback statement language.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.CallbackComposition

def Branch (strict : Bool) (src : String) : Prop :=
  ∃ ts ss, LexedWith BranchScripts.lexAll strict src ts ∧
    BranchScripts.parse ts = some ss ∧ ss ≠ [] ∧
    ss.any BranchScripts.conditional = true ∧ Complete ss

def Accessors (strict : Bool) (src : String) : Prop :=
  ∃ a b ts ss, LexedWith (AccessorScan.lexCut a b) strict src ts ∧
    AccessorScripts.parse ts = some ss ∧ ss.any AccessorScripts.defines = true ∧ Complete ss

variable {strict : Bool} {src : String}

theorem branch_iff : Branch strict src ↔ BranchScripts.Pass strict src := by
  constructor
  · rintro ⟨ts,xs,lex,read,ne,branch,ok⟩
    exact ⟨ts,xs,lex,read,ne,branch,complete_iff.mp ok⟩
  · rintro ⟨ts,xs,lex,read,ne,branch,ok⟩
    exact ⟨ts,xs,lex,read,ne,branch,complete_iff.mpr ok⟩

theorem accessors_iff : Accessors strict src ↔ AccessorScripts.Pass strict src := by
  constructor
  · rintro ⟨a,b,ts,xs,lex,read,descriptors,ok⟩
    exact ⟨a,b,ts,xs,lex,read,descriptors,complete_iff.mp ok⟩
  · rintro ⟨a,b,ts,xs,lex,read,descriptors,ok⟩
    exact ⟨a,b,ts,xs,lex,read,descriptors,complete_iff.mpr ok⟩

end JsProof.Test262.CallbackComposition
