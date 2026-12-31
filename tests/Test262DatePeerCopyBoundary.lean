import Test262DatePeerCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePeerCopy.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DatePeerCopy.lexAll s | return false
  return (DatePeerCopy.parse ts).isSome

theorem excluded_arrow : admitted r#"Date.prototype.toString = Date.prototype.valueOf = null;
var d = new Date(new Date(11));assert.sameValue(d.getTime(),11);
Date.prototype.valueOf = ()
=> 72; d = new Date(new Date(13));assert.sameValue(d.getTime(),13);
var D=$262.createRealm().global.Date;
D.prototype.toString = D.prototype.valueOf = null;
var d = new Date(new D(17));assert.sameValue(d.getTime(),17);
D.prototype.valueOf = () => 72; d = new Date(new D(19));assert.sameValue(d.getTime(),19);
"# = false := by kernel_rfl
theorem excluded_external : admitted r#"Date.prototype.toString = Date.prototype.valueOf = null;
var d = new Date(new Date(11));assert.sameValue(d.getTime(),11);
Date.prototype.valueOf = () => 72; d = new Date(new Date(13));assert.sameValue(d.getTime(),13);
var D=$262.createRealm().global.Date;
D.prototype.toString = D.prototype.valueOf = null;
var d = new D(new D(17));assert.sameValue(d.getTime(),17);
D.prototype.valueOf = () => 72; d = new Date(new D(19));assert.sameValue(d.getTime(),19);
"# = false := by kernel_rfl
theorem excluded_substitute : admitted r#"Date.prototype.toString = Date.prototype.valueOf = null;
var d = new Date(new Date(11));assert.sameValue(d.getTime(),11);
Date.prototype.valueOf = () => 72; d = new Date(new Date(13));assert.sameValue(d.getTime(),13);
var D=$262.createRealm().global.Date;
D.prototype.toString = Date.prototype.valueOf = null;
var d = new Date(new D(17));assert.sameValue(d.getTime(),17);
D.prototype.valueOf = () => 72; d = new Date(new D(19));assert.sameValue(d.getTime(),19);
"# = false := by kernel_rfl
theorem excluded_realm : admitted r#"Date.prototype.toString = Date.prototype.valueOf = null;
var d = new Date(new Date(11));assert.sameValue(d.getTime(),11);
Date.prototype.valueOf = () => 72; d = new Date(new Date(13));assert.sameValue(d.getTime(),13);
var D=$262.createRealm(1).global.Date;
D.prototype.toString = D.prototype.valueOf = null;
var d = new Date(new D(17));assert.sameValue(d.getTime(),17);
D.prototype.valueOf = () => 72; d = new Date(new D(19));assert.sameValue(d.getTime(),19);
"# = false := by kernel_rfl
theorem excluded_execute : admitted r#"Date.prototype.toString = Date.prototype.valueOf = null;
var d = new Date(new Date(11));assert.sameValue(d.getTime(),11);
Date.prototype.valueOf = () => foo(); d = new Date(new Date(13));assert.sameValue(d.getTime(),13);
var D=$262.createRealm().global.Date;
D.prototype.toString = D.prototype.valueOf = null;
var d = new Date(new D(17));assert.sameValue(d.getTime(),17);
D.prototype.valueOf = () => 72; d = new Date(new D(19));assert.sameValue(d.getTime(),19);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DatePeerCopy.Boundary.excluded_arrow
#print axioms JsProof.Test262.DatePeerCopy.Boundary.excluded_external
#print axioms JsProof.Test262.DatePeerCopy.Boundary.excluded_substitute
#print axioms JsProof.Test262.DatePeerCopy.Boundary.excluded_realm
#print axioms JsProof.Test262.DatePeerCopy.Boundary.excluded_execute

end JsProof.Test262.DatePeerCopy.Boundary
