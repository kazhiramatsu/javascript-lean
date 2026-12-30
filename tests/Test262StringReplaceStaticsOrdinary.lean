import Test262StringReplaceStatics
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceStatics.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplaceStatics.lexAll s | none
  let c ← StringReplaceStatics.parse ts
  return StringReplaceStatics.check c

theorem once : checked r#"/x/.exec("x");
var before={"source":RegExp.source,"$`":RegExp.leftContext,"$'":RegExp.rightContext,"$&":RegExp.lastMatch,"$1":RegExp.$1,"$2":RegExp.$2};
var text="Xa!";
var searchValue="a";
var replaceValue;
replaceValue=function(matchStr,matchStart,textStr){
  assert.sameValue(matchStr,searchValue);
  assert.sameValue(matchStart,1);
  assert.sameValue(textStr,text);
  return "Q";
};
var result=text.replace(searchValue,replaceValue);
assert.sameValue(result,"XQ!");
for(var ident in before) assert.sameValue(RegExp[ident],before[ident]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceStatics.Ordinary.once

end JsProof.Test262.StringReplaceStatics.Ordinary
