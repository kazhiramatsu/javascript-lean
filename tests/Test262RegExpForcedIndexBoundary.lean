import Test262RegExpForcedIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpForcedIndex.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpForcedIndex.lexAll s | return false
  return (RegExpForcedIndex.parse ts).isSome

theorem excluded_overflow : admitted r#"var r=/./u;var execWasCalled=false;
var coercibleIndex={valueOf:function(){return Math.pow(2,55);},};
var result={length:1,0:"",index:0,};
r.exec=function(){if(execWasCalled){return null;}r.lastIndex=coercibleIndex;execWasCalled=true;return result;};
assert.sameValue(r[Symbol.replace]("uv","Y"),"Yuv");
assert.sameValue(r.lastIndex,Math.pow(2,53));"# = false := by kernel_rfl
theorem excluded_call : admitted r#"var r=/./g;var execWasCalled=false;
var coercibleIndex={valueOf:function(input){return Math.pow(2,54);},};
var result={length:1,0:"",index:0,};
r.exec=function(){if(execWasCalled){return null;}r.lastIndex=coercibleIndex;execWasCalled=true;return result;};
assert.sameValue(r[Symbol.replace]("uv","Y"),"Yuv");
assert.sameValue(r.lastIndex,Math.pow(2,53));"# = false := by kernel_rfl
theorem excluded_return_break : admitted r#"var r=/./g;var execWasCalled=false;
var coercibleIndex={valueOf:function(){return
Math.pow(2,54);},};
var result={length:1,0:"",index:0,};
r.exec=function(){if(execWasCalled){return null;}r.lastIndex=coercibleIndex;execWasCalled=true;return result;};
assert.sameValue(r[Symbol.replace]("uv","Y"),"Yuv");
assert.sameValue(r.lastIndex,Math.pow(2,53));"# = false := by kernel_rfl
theorem excluded_order : admitted r#"var r=/./g;var execWasCalled=false;
var coercibleIndex={valueOf:function(){return Math.pow(2,54);},};
var result={length:1,0:"",index:0,};
r.exec=function(){if(execWasCalled){return null;}execWasCalled=true;r.lastIndex=coercibleIndex;return result;};
assert.sameValue(r[Symbol.replace]("uv","Y"),"Yuv");
assert.sameValue(r.lastIndex,Math.pow(2,53));"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var r=/./g;var execWasCalled=false;
var coercibleIndex={valueOf:function(){return Math.pow(2,54);},};
var result={length:1,0:"",index:0,};
r.exec=function(){if(execWasCalled){return null;}r.lastIndex=coercibleIndex;execWasCalled=true;return result;};
assert.sameValue(r[Symbol.replace]("uv","Y"),"Yuv");
assert.sameValue(r.lastIndex,Math.pow(2,53));;"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpForcedIndex.Boundary.excluded_overflow
#print axioms JsProof.Test262.RegExpForcedIndex.Boundary.excluded_call
#print axioms JsProof.Test262.RegExpForcedIndex.Boundary.excluded_return_break
#print axioms JsProof.Test262.RegExpForcedIndex.Boundary.excluded_order
#print axioms JsProof.Test262.RegExpForcedIndex.Boundary.excluded_extra

end JsProof.Test262.RegExpForcedIndex.Boundary
