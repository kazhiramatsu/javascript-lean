import Test262DatePeerCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePeerCopy.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DatePeerCopy.lexAll s | none
  let c ← DatePeerCopy.parse ts
  return DatePeerCopy.check c

theorem wrong_peer : checked r#"Date.prototype.toString = Date.prototype.valueOf = null;
var d = new Date(new Date(11));assert.sameValue(d.getTime(),11);
Date.prototype.valueOf = () => 72; d = new Date(new Date(13));assert.sameValue(d.getTime(),13);
var D=$262.createRealm().global.Date;
D.prototype.toString = D.prototype.valueOf = null;
var d = new Date(new D(17));assert.sameValue(d.getTime(),17);
D.prototype.valueOf = () => 72; d = new Date(new D(19));assert.sameValue(d.getTime(),72);
"# = some false := by kernel_rfl
theorem wrong_home : checked r#"Date.prototype.toString = Date.prototype.valueOf = null;
var d = new Date(new Date(11));assert.sameValue(d.getTime(),72);
Date.prototype.valueOf = () => 72; d = new Date(new Date(13));assert.sameValue(d.getTime(),13);
var D=$262.createRealm().global.Date;
D.prototype.toString = D.prototype.valueOf = null;
var d = new Date(new D(17));assert.sameValue(d.getTime(),17);
D.prototype.valueOf = () => 72; d = new Date(new D(19));assert.sameValue(d.getTime(),19);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DatePeerCopy.Wrong.wrong_peer
#print axioms JsProof.Test262.DatePeerCopy.Wrong.wrong_home

end JsProof.Test262.DatePeerCopy.Wrong
