import ObjectLiteralCallbackExecution
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000

namespace JsProof.Objects.LiteralCallback.Tests
open Values (Text Number)
open Strings

def h : Heap Nat := ⟨[],7⟩
def extra : Body := .slice .found true
def run (s q : Text) (b : Body) := (Functional.run (methods 2 b) .all (job 2 s q) h).map
  fun t => (t.result,t.attempted,t.heap)

theorem duplicate :
    run [97,98,97] [97] extra =
      some (.normal [97,45,97,98,97,45,97],[0,2],h) := by kernel_rfl

theorem surrogate :
    run [0xd83d,0xde01] [] (.constant [36,38]) =
      some (.normal [36,38,0xd83d,36,38,0xde01,36,38],[0,1,2],h) := by kernel_rfl

theorem raw_dollar :
    (Body.constant [36,38,36]).template = [36,36,38,36,36] := by kernel_rfl

theorem isolated :
    run [0xd800,42,0xdc00] [42] (.slice .after true) =
      some (.normal [0xd800,0xdc00,45,0xdc00,0xdc00],[1],h) := by kernel_rfl

theorem front :
    run [945,946,947,946] [946] (.slice .before false) =
      some (.normal [945,945,947,945,946,947],[1,3],h) := by kernel_rfl

theorem non_overlap :
    run [97,97,97] [97,97] (.constant []) = some (.normal [97],[0],h) := by kernel_rfl

theorem miss :
    run [] [97] extra = some (.normal [],[],h) := by kernel_rfl

theorem empty_both :
    run [] [] extra = some (.normal [45],[0],h) := by kernel_rfl

theorem wrong_receiver :
    invoke 2 extra h (.object 2) (.object 2) ((job 2 [] []).args 0) = none := by kernel_rfl

theorem wrong_function :
    invoke 2 extra h (.object 1) .undef ((job 2 [] []).args 0) = none := by kernel_rfl

theorem reversed :
    runBody extra [.primitive (.number (.ofNat 0)),.primitive (.text [3]),.primitive (.text [3])] =
      none := by kernel_rfl

theorem lost :
    runBody extra [.primitive (.text []),.primitive (.number (.ofNat 0))] = none := by kernel_rfl

theorem past :
    runBody extra ((job 2 [3] [3]).args 1) = none := by kernel_rfl

theorem negative_zero :
    runBody extra [.primitive (.text []),.primitive (.number (.ofBits 0x8000000000000000)),
      .primitive (.text [])] = none := by kernel_rfl

#print axioms JsProof.Objects.LiteralCallback.Tests.duplicate
#print axioms JsProof.Objects.LiteralCallback.Tests.surrogate
#print axioms JsProof.Objects.LiteralCallback.Tests.raw_dollar
#print axioms JsProof.Objects.LiteralCallback.Tests.isolated
#print axioms JsProof.Objects.LiteralCallback.Tests.front
#print axioms JsProof.Objects.LiteralCallback.Tests.non_overlap
#print axioms JsProof.Objects.LiteralCallback.Tests.miss
#print axioms JsProof.Objects.LiteralCallback.Tests.empty_both
#print axioms JsProof.Objects.LiteralCallback.Tests.wrong_receiver
#print axioms JsProof.Objects.LiteralCallback.Tests.wrong_function
#print axioms JsProof.Objects.LiteralCallback.Tests.reversed
#print axioms JsProof.Objects.LiteralCallback.Tests.lost
#print axioms JsProof.Objects.LiteralCallback.Tests.past
#print axioms JsProof.Objects.LiteralCallback.Tests.negative_zero

end JsProof.Objects.LiteralCallback.Tests
