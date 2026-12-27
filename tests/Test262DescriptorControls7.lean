import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls7

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem throw_expected_ok : checked .both false r#"var obj = {}; Object.preventExtensions(obj); try { Object.defineProperty(obj, "x", {value: 1}); throw new Test262Error("accepted"); } catch (e) { assert(e instanceof TypeError); }
assert.sameValue(obj.x, undefined);"# = some true := by kernel_rfl

theorem throw_expected_changed : checked .both false r#"var obj = {}; Object.preventExtensions(obj); try { Object.defineProperty(obj, "x", {value: 1}); throw new Test262Error("accepted"); } catch (e) { assert(e instanceof TypeError); }
assert.sameValue(obj.x, 1);"# = some false := by kernel_rfl

theorem catch_without_sentinel_ok : checked .both false r#"var obj = {}; try { Object.defineProperty(obj, "x", {value: 2}); } catch (e) { assert(e instanceof TypeError); }
assert.sameValue(obj.x, 2);"# = some true := by kernel_rfl

theorem catch_without_sentinel_changed : checked .both false r#"var obj = {}; try { Object.defineProperty(obj, "x", {value: 2}); } catch (e) { assert(e instanceof TypeError); }
assert.sameValue(obj.x, undefined);"# = some false := by kernel_rfl

theorem guarded_error_ok : checked .both false r#"var obj = {}; Object.preventExtensions(obj); try { Object.defineProperty(obj, "x", {}); throw new Test262Error("accepted"); } catch (e) { if (!(e instanceof TypeError)) { throw new Test262Error("bad" + e); } }
assert.sameValue(Object.isExtensible(obj), false);"# = some true := by kernel_rfl

theorem guarded_error_changed : checked .both false r#"var obj = {}; Object.preventExtensions(obj); try { Object.defineProperty(obj, "x", {}); throw new Test262Error("accepted"); } catch (e) { if (!(e instanceof TypeError)) { throw new Test262Error("bad" + e); } }
assert.sameValue(Object.isExtensible(obj), true);"# = some false := by kernel_rfl

theorem partial_state_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, "b", {value: 1}); try { Object.defineProperties(obj, {a: {value: 2}, b: {value: 3}}); throw new Test262Error("accepted"); } catch (e) { assert(e instanceof TypeError); }
assert.sameValue(obj.a, 2);"# = some true := by kernel_rfl

theorem partial_state_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, "b", {value: 1}); try { Object.defineProperties(obj, {a: {value: 2}, b: {value: 3}}); throw new Test262Error("accepted"); } catch (e) { assert(e instanceof TypeError); }
assert.sameValue(obj.a, undefined);"# = some false := by kernel_rfl

theorem unchanged_slot_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, "x", {value: 1}); try { Object.defineProperty(obj, "x", {value: 2}); } catch (e) { assert(e instanceof TypeError); }
assert.sameValue(obj.x, 1);"# = some true := by kernel_rfl

theorem unchanged_slot_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, "x", {value: 1}); try { Object.defineProperty(obj, "x", {value: 2}); } catch (e) { assert(e instanceof TypeError); }
assert.sameValue(obj.x, 2);"# = some false := by kernel_rfl

theorem catch_and_continue_ok : checked .both false r#"var obj = {}; try { Object.defineProperty(obj, "x", {get: 1}); } catch (e) { assert(e instanceof TypeError); } obj.x = 3;
assert.sameValue(obj.x, 3);"# = some true := by kernel_rfl

theorem catch_and_continue_changed : checked .both false r#"var obj = {}; try { Object.defineProperty(obj, "x", {get: 1}); } catch (e) { assert(e instanceof TypeError); } obj.x = 3;
assert.sameValue(obj.x, undefined);"# = some false := by kernel_rfl

theorem inherited_getter_ok : checked .both false r#"var Make = function() {}; var p = {}; Object.defineProperty(p, "x", {get: function() { return 7; }}); Make.prototype = p; var child = new Make();
assert.sameValue(child.x, 7);"# = some true := by kernel_rfl

theorem inherited_getter_changed : checked .both false r#"var Make = function() {}; var p = {}; Object.defineProperty(p, "x", {get: function() { return 7; }}); Make.prototype = p; var child = new Make();
assert.sameValue(child.x, undefined);"# = some false := by kernel_rfl

theorem inherited_setter_ok : checked .both false r#"var hits = 0; var Make = function() {}; Object.defineProperty(Make.prototype, "x", {set: function(v) { hits = v; }}); var child = new Make(); child.x = 4;
assert.sameValue(hits, 4);"# = some true := by kernel_rfl

theorem inherited_setter_changed : checked .both false r#"var hits = 0; var Make = function() {}; Object.defineProperty(Make.prototype, "x", {set: function(v) { hits = v; }}); var child = new Make(); child.x = 4;
assert.sameValue(hits, 0);"# = some false := by kernel_rfl

theorem own_helper_ok : checked .both true r#"var Make = function() {}; var child = new Make(); child.x = 4; verifyProperty(child, "x", {value: 4, configurable: true});
assert.sameValue(child.x, undefined);"# = some true := by kernel_rfl

theorem own_helper_changed : checked .both true r#"var Make = function() {}; var child = new Make(); child.x = 4; verifyProperty(child, "x", {value: 4, configurable: true});
assert.sameValue(child.x, 4);"# = some false := by kernel_rfl

theorem alias_constructor_ok : checked .both false r#"var Make = function() {}; var Ctor = Make; Ctor.prototype = {x: 3}; var child = new Make();
assert.sameValue(child.x, 3);"# = some true := by kernel_rfl

theorem alias_constructor_changed : checked .both false r#"var Make = function() {}; var Ctor = Make; Ctor.prototype = {x: 3}; var child = new Make();
assert.sameValue(child.x, undefined);"# = some false := by kernel_rfl

theorem missing_argument_ok : checked .both false r#"var value = 3; var SetValue = function(a) { value = a; }; SetValue();
assert.sameValue(value, undefined);"# = some true := by kernel_rfl

theorem missing_argument_changed : checked .both false r#"var value = 3; var SetValue = function(a) { value = a; }; SetValue();
assert.sameValue(value, 3);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls7.throw_expected_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.throw_expected_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.catch_without_sentinel_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.catch_without_sentinel_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.guarded_error_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.guarded_error_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.partial_state_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.partial_state_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.unchanged_slot_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.unchanged_slot_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.catch_and_continue_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.catch_and_continue_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.inherited_getter_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.inherited_getter_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.inherited_setter_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.inherited_setter_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.own_helper_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.own_helper_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.alias_constructor_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.alias_constructor_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls7.missing_argument_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls7.missing_argument_changed

end JsProof.Test262.DescriptorScripts.Controls7
