import ObjectLiteralMatrixProgram
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace JsProof.Objects.LiteralMatrix.Tests
open Values (Text)

def short : List Row :=
  [⟨[36,36],.constant [36]⟩,⟨[36,96,45,36,96],.slice .before true⟩,
   ⟨[36,39],.slice .after false⟩,⟨[36,38],.slice .found false⟩]

def small : Program :=
  ⟨short,[
    ⟨true,[⟨[956],.construct [958]⟩]⟩,
    ⟨false,[⟨[3,5],.epsilon⟩,⟨[],.epsilon⟩]⟩,
    ⟨false,[⟨[0xd810,0xdc04],.construct [0xdc04]⟩]⟩]⟩

theorem valid : small.valid = true := by kernel_rfl

theorem complete : Satisfied small := satisfied valid

theorem every :
    ∃ fn h t, Compared fn ⟨[36,39],.slice .after false⟩ false ⟨[3,5],.epsilon⟩ h t :=
  complete.every (g := ⟨false,[⟨[3,5],.epsilon⟩,⟨[],.epsilon⟩]⟩)
    (List.Mem.tail _ (List.Mem.head _))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _)

theorem wrong_pair : registered [⟨[36,38],.slice .after false⟩] = false := by kernel_rfl

theorem duplicate :
    registered [⟨[120],.constant [120]⟩,⟨[120],.constant [120]⟩] = false := by kernel_rfl

theorem lexical : registered [⟨[48],.constant [48]⟩] = false := by kernel_rfl

theorem reserved :
    registered [⟨[95,95,112,114,111,116,111,95,95],.constant [95,95,112,114,111,116,111,95,95]⟩]
      = false := by kernel_rfl

theorem matcher : Query.valid true ⟨[7],.construct [7]⟩ = false := by kernel_rfl

theorem epsilon : Query.valid true ⟨[],.epsilon⟩ = false := by kernel_rfl

theorem braced : Query.valid false ⟨[],.construct [120,123,50,125]⟩ = false := by kernel_rfl

theorem wildcard : Query.valid false ⟨[],.construct [46]⟩ = false := by kernel_rfl

theorem slash : Query.valid false ⟨[],.construct [92,110]⟩ = false := by kernel_rfl

theorem long_input : Query.valid false ⟨List.replicate 65 120,.epsilon⟩ = false := by kernel_rfl

theorem invalid : Query.valid false ⟨[65536],.epsilon⟩ = false := by kernel_rfl

#print axioms JsProof.Objects.LiteralMatrix.Tests.valid
#print axioms JsProof.Objects.LiteralMatrix.Tests.complete
#print axioms JsProof.Objects.LiteralMatrix.Tests.every
#print axioms JsProof.Objects.LiteralMatrix.Tests.wrong_pair
#print axioms JsProof.Objects.LiteralMatrix.Tests.duplicate
#print axioms JsProof.Objects.LiteralMatrix.Tests.lexical
#print axioms JsProof.Objects.LiteralMatrix.Tests.reserved
#print axioms JsProof.Objects.LiteralMatrix.Tests.matcher
#print axioms JsProof.Objects.LiteralMatrix.Tests.epsilon
#print axioms JsProof.Objects.LiteralMatrix.Tests.braced
#print axioms JsProof.Objects.LiteralMatrix.Tests.wildcard
#print axioms JsProof.Objects.LiteralMatrix.Tests.slash
#print axioms JsProof.Objects.LiteralMatrix.Tests.long_input
#print axioms JsProof.Objects.LiteralMatrix.Tests.invalid

end JsProof.Objects.LiteralMatrix.Tests
