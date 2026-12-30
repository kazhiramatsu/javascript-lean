import Test262StringRawAssign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawAssign.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRawAssign.lexAll s | none
  let c ← StringRawAssign.parse ts
  return StringRawAssign.check c

theorem changes : checked r#"var p=[]; p.raw={length:1,0:"x"};assert.sameValue(String.raw(p),"x");p.raw=["t","y"];assert.sameValue(String.raw(p,"r"),"try");"# = some true := by kernel_rfl
theorem holes : checked r#"var q=[];q.raw={size:4,0:"Q"};assert.sameValue(String.raw(q),"");q.raw={length:2,"1":"Q"};assert.sameValue(String.raw(q,"Y"),"undefinedYQ");"# = some true := by kernel_rfl
theorem omitted : checked r#"assert.throws(TypeError,function(){String.raw();});assert.sameValue(String.raw.length,1);var t=[];assert.throws(TypeError,function(){String.raw(t);});t.raw=[];assert.sameValue(String.raw(t),"");"# = some true := by kernel_rfl
theorem escape : checked r#"var row=[];row.raw=["\r\n","!"];assert.sameValue(String.raw(row,"\t","ignored"),"\r\n\t!");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringRawAssign.Ordinary.changes
#print axioms JsProof.Test262.StringRawAssign.Ordinary.holes
#print axioms JsProof.Test262.StringRawAssign.Ordinary.omitted
#print axioms JsProof.Test262.StringRawAssign.Ordinary.escape

end JsProof.Test262.StringRawAssign.Ordinary
