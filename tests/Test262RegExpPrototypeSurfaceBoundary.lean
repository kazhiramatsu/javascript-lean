import Test262RegExpPrototypeSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPrototypeSurface.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpPrototypeSurface.lexAll s | return false
  return (RegExpPrototypeSurface.parse ts).isSome

theorem excluded_wrong_name : admitted r#"const p = RegExp.prototype;
let n = "x";
if (Object.prototype.toSource) { n = "x" + n; }
if (Symbol.matchAll) { n += ",x"; }
assert.compareArray(Reflect.ownKeys(p).map(String).sort(),n.split(",").sort());
function pick(label){return Object.getOwnPropertyDescriptor(p,p).get.call(p);}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(p.toString(),"/(?:)/");
assert.throws(TypeError,()=>p.compile("z",""));
assert.throws(TypeError,()=>p.test("z"));
assert.throws(TypeError,()=>p.exec("z"));"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"const p = RegExp.prototype;
let n = "x";
if (Object.prototype.toSource) { n = "x" + n; }
if (Symbol.matchAll) { n += ",x"; }
assert.compareArray(Reflect.ownKeys(p).map(String).sort(),n.split(",").sort());
function pick(label){return Object.getOwnPropertyDescriptor(p,label).get.call(RegExp);}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(p.toString(),"/(?:)/");
assert.throws(TypeError,()=>p.compile("z",""));
assert.throws(TypeError,()=>p.test("z"));
assert.throws(TypeError,()=>p.exec("z"));"# = false := by kernel_rfl
theorem excluded_not_own : admitted r#"const p = RegExp.prototype;
let n = "x";
if (Object.prototype.toSource) { n = "x" + n; }
if (Symbol.matchAll) { n += ",x"; }
assert.compareArray(Reflect.keys(p).map(String).sort(),n.split(",").sort());
function pick(label){return Object.getOwnPropertyDescriptor(p,label).get.call(p);}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(p.toString(),"/(?:)/");
assert.throws(TypeError,()=>p.compile("z",""));
assert.throws(TypeError,()=>p.test("z"));
assert.throws(TypeError,()=>p.exec("z"));"# = false := by kernel_rfl
theorem excluded_gap : admitted r#"const p = RegExp.prototype;
let n = "x";
if (Object.prototype.toSource) { n = "x" + n; }
if (Symbol.matchAll) { n + = ",x"; }
assert.compareArray(Reflect.ownKeys(p).map(String).sort(),n.split(",").sort());
function pick(label){return Object.getOwnPropertyDescriptor(p,label).get.call(p);}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(p.toString(),"/(?:)/");
assert.throws(TypeError,()=>p.compile("z",""));
assert.throws(TypeError,()=>p.test("z"));
assert.throws(TypeError,()=>p.exec("z"));"# = false := by kernel_rfl
theorem excluded_arrow_gap : admitted r#"const p = RegExp.prototype;
let n = "x";
if (Object.prototype.toSource) { n = "x" + n; }
if (Symbol.matchAll) { n += ",x"; }
assert.compareArray(Reflect.ownKeys(p).map(String).sort(),n.split(",").sort());
function pick(label){return Object.getOwnPropertyDescriptor(p,label).get.call(p);}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(p.toString(),"/(?:)/");
assert.throws(TypeError,()
=>p.compile("z",""));
assert.throws(TypeError,()=>p.test("z"));
assert.throws(TypeError,()=>p.exec("z"));"# = false := by kernel_rfl
theorem excluded_return_gap : admitted r#"const p = RegExp.prototype;
let n = "x";
if (Object.prototype.toSource) { n = "x" + n; }
if (Symbol.matchAll) { n += ",x"; }
assert.compareArray(Reflect.ownKeys(p).map(String).sort(),n.split(",").sort());
function pick(label){return
Object.getOwnPropertyDescriptor(p,label).get.call(p);}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(p.toString(),"/(?:)/");
assert.throws(TypeError,()=>p.compile("z",""));
assert.throws(TypeError,()=>p.test("z"));
assert.throws(TypeError,()=>p.exec("z"));"# = false := by kernel_rfl
theorem excluded_delayed : admitted r#"const p = RegExp.prototype;
let n = "x";
if (Object.prototype.toSource) { n = "x" + n; }
if (Symbol.matchAll) { n += ",x"; }
assert.compareArray(Reflect.ownKeys(p).map(String).sort(),n.split(",").sort());
function pick(label){return Object.getOwnPropertyDescriptor(p,label).get.call(p);}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(p.toString(),"/(?:)/");
assert.throws(TypeError,()=>p.compile("z",""));
assert.throws(TypeError,()=>p.exec("z"));
assert.throws(TypeError,()=>p.exec("z"));"# = false := by kernel_rfl
theorem excluded_postlude : admitted r#"const p = RegExp.prototype;
let n = "x";
if (Object.prototype.toSource) { n = "x" + n; }
if (Symbol.matchAll) { n += ",x"; }
assert.compareArray(Reflect.ownKeys(p).map(String).sort(),n.split(",").sort());
function pick(label){return Object.getOwnPropertyDescriptor(p,label).get.call(p);}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(p.toString(),"/(?:)/");
assert.throws(TypeError,()=>p.compile("z",""));
assert.throws(TypeError,()=>p.test("z"));
assert.throws(TypeError,()=>p.exec("z")); call();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpPrototypeSurface.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.RegExpPrototypeSurface.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.RegExpPrototypeSurface.Boundary.excluded_not_own
#print axioms JsProof.Test262.RegExpPrototypeSurface.Boundary.excluded_gap
#print axioms JsProof.Test262.RegExpPrototypeSurface.Boundary.excluded_arrow_gap
#print axioms JsProof.Test262.RegExpPrototypeSurface.Boundary.excluded_return_gap
#print axioms JsProof.Test262.RegExpPrototypeSurface.Boundary.excluded_delayed
#print axioms JsProof.Test262.RegExpPrototypeSurface.Boundary.excluded_postlude

end JsProof.Test262.RegExpPrototypeSurface.Boundary
