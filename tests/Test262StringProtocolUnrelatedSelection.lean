import Test262StringProtocolUnrelated
import Test262Reflexivity

/-! One symbol identity is the entire difference between these local
scripts. Wrong assertions need to fail under both proof profiles. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringProtocolUnrelated.Selection

def evaluate (symbol : String) (length : String) : Option (Bool × Bool) := do
  let src := "Object.defineProperty(Boolean.prototype,Symbol." ++ symbol ++
    ",{get:function(){throw new Test262Error('bad');},});var p=false;" ++
    "const it='xyz'.matchAll(p);const a=Array.from(it);assert.sameValue(a.length," ++
    length ++ ");"
  let .ok ts := lexAll src | none
  let p ← parse ts
  return (check p,StringEdition.check p)

theorem unrelated : evaluate "match" "0" = some (true,false) := by kernel_rfl
theorem related : evaluate "matchAll" "0" = some (false,true) := by kernel_rfl
theorem wrong : evaluate "match" "1" = some (false,false) := by kernel_rfl

#print axioms JsProof.Test262.StringProtocolUnrelated.Selection.unrelated
#print axioms JsProof.Test262.StringProtocolUnrelated.Selection.related
#print axioms JsProof.Test262.StringProtocolUnrelated.Selection.wrong

end JsProof.Test262.StringProtocolUnrelated.Selection
