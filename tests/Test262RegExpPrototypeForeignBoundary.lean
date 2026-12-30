import Test262RegExpPrototypeForeign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPrototypeForeign.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpPrototypeForeign.lexAll s | return false
  return (RegExpPrototypeForeign.parse ts).isSome

theorem excluded_guest : admitted r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(RegExp.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof remote.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = false := by kernel_rfl
theorem excluded_foreign_descriptor : admitted r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(klass.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof remote.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = fn; }
    assert.sameValue(fault instanceof TypeError || fault instanceof remote.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = false := by kernel_rfl
theorem excluded_global_error : admitted r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof klass.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function probe(Object) {
  var klass = Object.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof Object.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = false := by kernel_rfl
theorem excluded_or_space : admitted r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError | | fault instanceof remote.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = false := by kernel_rfl
theorem excluded_impure : admitted r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof remote.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global); side();"# = false := by kernel_rfl
theorem excluded_leak : admitted r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof remote.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm(42).global);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpPrototypeForeign.Boundary.excluded_guest
#print axioms JsProof.Test262.RegExpPrototypeForeign.Boundary.excluded_foreign_descriptor
#print axioms JsProof.Test262.RegExpPrototypeForeign.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpPrototypeForeign.Boundary.excluded_global_error
#print axioms JsProof.Test262.RegExpPrototypeForeign.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpPrototypeForeign.Boundary.excluded_or_space
#print axioms JsProof.Test262.RegExpPrototypeForeign.Boundary.excluded_impure
#print axioms JsProof.Test262.RegExpPrototypeForeign.Boundary.excluded_leak

end JsProof.Test262.RegExpPrototypeForeign.Boundary
