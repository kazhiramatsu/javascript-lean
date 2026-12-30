import Test262IntlSegmentString

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
namespace JsProof.Test262.IntlSegmentString.Tests
open Values Objects
open GeneratorMeta (ascii)

example : Argument.null.input = ascii "null" ∧ Argument.null.message = [] := ⟨rfl,rfl⟩
example : Argument.omitted.args ≠ Argument.undef.args := by intro h; cases h
example : Argument.omitted.input = Argument.undef.input := rfl
example : check ⟨.array,ascii "a"⟩ = true := by kernel_rfl
example : check ⟨.array,ascii "a,b"⟩ = false := by kernel_rfl
example : check ⟨.plain,ascii "["⟩ = true := by kernel_rfl
example : verify [] = false := rfl
example : ¬ Collected .array (witness .array) [97,44,98] := wrong (by decide)
example (id : SymbolId) :
    Intl.Segments.segment IntlSegments.segmentsProto IntlSegments.slots
      (.object IntlSegments.segmenterId) (.symbol id) (scene []) asInput =
        some (.typeError,scene []) := symbol id

def arrayOK (s : String) :=
  match lexAll s with
  | .ok ts => (table 32 ts).any fun (p : Program × Tokens) => p.2.isEmpty && verify p.1
  | _ => false

example : arrayOK "[[1.23],'1.23'],[[true],'true'],]" = true := by kernel_rfl
example : arrayOK "[[1.234],'1.23'],]" = false := by kernel_rfl
example : arrayOK "[[['a','x']],'a'],]" = false := by kernel_rfl
example : arrayOK "[[{}],'object'],]" = false := by kernel_rfl
end JsProof.Test262.IntlSegmentString.Tests

#print axioms JsProof.Test262.IntlSegmentString.passBoth
#print axioms JsProof.Test262.IntlSegmentString.verified
