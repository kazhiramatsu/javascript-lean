import Test262RegExpPrototypeForeign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPrototypeForeign.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpPrototypeForeign.lexAll s | none
  let c ← RegExpPrototypeForeign.parse ts
  return RegExpPrototypeForeign.check c

theorem kind_error : checked r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "object");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof remote.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = some false := by kernel_rfl
theorem uncaught : checked r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof remote.TypeError, false);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = some false := by kernel_rfl
theorem wrong_flags : checked r#"function probe(remote) {
  var klass = remote.RegExp;
  for (let label of ["hasIndices", "dotAll", "source", "unicodeSets"]) {
    let fn = Object.getOwnPropertyDescriptor(RegExp.prototype, label).get;
    assert.sameValue(typeof fn, "function");
    let fault;
    try { fn.call(klass.prototype); } catch (err) { fault = err; }
    assert.sameValue(fault instanceof TypeError || fault instanceof remote.TypeError, true);
  }
  let allBits = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags").get;
  assert.sameValue(allBits.call(klass.prototype), "d");
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "/(?:)/");
}
probe($262.createRealm().global);"# = some false := by kernel_rfl
theorem wrong_source : checked r#"function probe(remote) {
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
  assert.sameValue(RegExp.prototype.toString.call(klass.prototype), "//");
}
probe($262.createRealm().global);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpPrototypeForeign.Wrong.kind_error
#print axioms JsProof.Test262.RegExpPrototypeForeign.Wrong.uncaught
#print axioms JsProof.Test262.RegExpPrototypeForeign.Wrong.wrong_flags
#print axioms JsProof.Test262.RegExpPrototypeForeign.Wrong.wrong_source

end JsProof.Test262.RegExpPrototypeForeign.Wrong
