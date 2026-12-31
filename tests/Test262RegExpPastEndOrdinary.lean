import Test262RegExpPastEnd
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPastEnd.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpPastEnd.lexAll s | none
  let c ← RegExpPastEnd.parse ts
  return RegExpPastEnd.check c

theorem outside : checked r#"var R_g=/./g, R_y=/./y,R_gy=/./gy;
var S="Wu";var lastIndex;var bigLastIndexes=[8];
for(var i=0;i<bigLastIndexes.length;i++){
lastIndex=bigLastIndexes[i];
R_g.lastIndex=lastIndex;
R_y.lastIndex=lastIndex;
R_gy.lastIndex=lastIndex;
assert.sameValue(R_g.exec(S),null,""+S+"diff"+lastIndex);
assert.sameValue(R_y.exec(S),null,""+S+"diff"+lastIndex);
assert.sameValue(R_gy.exec(S),null,""+S+"diff"+lastIndex);
assert.sameValue(R_g.lastIndex,0,"x"+lastIndex+"");
assert.sameValue(R_y.lastIndex,0,"x"+lastIndex+"");
assert.sameValue(R_gy.lastIndex,0,"x"+lastIndex+"");
}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpPastEnd.Ordinary.outside

end JsProof.Test262.RegExpPastEnd.Ordinary
