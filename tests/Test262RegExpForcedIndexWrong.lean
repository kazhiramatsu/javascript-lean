import Test262RegExpForcedIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpForcedIndex.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpForcedIndex.lexAll s | none
  let c ← RegExpForcedIndex.parse ts
  return RegExpForcedIndex.check c

theorem wrong_cursor : checked r#"var r=/./g;var execWasCalled=false;
var coercibleIndex={valueOf:function(){return Math.pow(2,54);},};
var result={length:1,0:"",index:0,};
r.exec=function(){if(execWasCalled){return null;}r.lastIndex=coercibleIndex;execWasCalled=true;return result;};
assert.sameValue(r[Symbol.replace]("uv","Y"),"Yuv");
assert.sameValue(r.lastIndex,Math.pow(2,52));"# = some false := by kernel_rfl
theorem nonempty : checked r#"var r=/./g;var execWasCalled=false;
var coercibleIndex={valueOf:function(){return Math.pow(2,54);},};
var result={length:1,0:"u",index:0,};
r.exec=function(){if(execWasCalled){return null;}r.lastIndex=coercibleIndex;execWasCalled=true;return result;};
assert.sameValue(r[Symbol.replace]("uv","Y"),"Yv");
assert.sameValue(r.lastIndex,Math.pow(2,53));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpForcedIndex.Wrong.wrong_cursor
#print axioms JsProof.Test262.RegExpForcedIndex.Wrong.nonempty

end JsProof.Test262.RegExpForcedIndex.Wrong
