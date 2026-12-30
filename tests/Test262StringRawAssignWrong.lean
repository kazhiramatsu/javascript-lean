import Test262StringRawAssign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawAssign.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRawAssign.lexAll s | none
  let c ← StringRawAssign.parse ts
  return StringRawAssign.check c

theorem stale : checked r#"var p=[];p.raw=["r"];p.raw=["w"];assert.sameValue(String.raw(p),"r");"# = some false := by kernel_rfl
theorem missing : checked r#"var p=[];p.raw={0:'q',1:'p'};assert.sameValue(String.raw(p),"qp");"# = some false := by kernel_rfl
theorem extra : checked r#"var p=[];p.raw=['1','2'];assert.sameValue(String.raw(p,'x','!'),'1x2!');"# = some false := by kernel_rfl
theorem arity : checked r#"var p=[];p.raw=[];assert.sameValue(String.raw(p),"");assert.sameValue(String.raw.length,2);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringRawAssign.Wrong.stale
#print axioms JsProof.Test262.StringRawAssign.Wrong.missing
#print axioms JsProof.Test262.StringRawAssign.Wrong.extra
#print axioms JsProof.Test262.StringRawAssign.Wrong.arity

end JsProof.Test262.StringRawAssign.Wrong
