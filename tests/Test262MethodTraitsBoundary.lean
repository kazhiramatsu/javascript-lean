import Test262MethodTraits
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MethodTraits.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem different_key : accepted "if (!(String.prototype.slice.hasOwnProperty('name'))) { throw new Test262Error('unexpected' + String.prototype.slice.hasOwnProperty('length')); }if (String.prototype.slice.length !== 2) { throw new Test262Error('unexpected' + String.prototype.slice.length); }" = false := by kernel_rfl

theorem swapped : accepted "if (!(String.prototype.slice.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.slice.hasOwnProperty('length')); }if (String.prototype.substring.length !== 1) { throw new Test262Error('unexpected' + String.prototype.slice.length); }" = false := by kernel_rfl

theorem shadow : accepted "var TypeError=String.prototype.slice; try {var x=new TypeError; throw new Test262Error('unexpected '+(x));} catch(e){if ((e instanceof TypeError)!==true) { throw new Test262Error('unexpected' + (e)); }};" = false := by kernel_rfl

theorem wrong_alias : accepted "var f=String.prototype.charAt; try {var x=new g; throw new Test262Error('unexpected '+(x));} catch(e){if ((e instanceof TypeError)!==true) { throw new Test262Error('unexpected' + (e)); }};" = false := by kernel_rfl

theorem catch_shadow : accepted "var f=String.prototype.slice; try {var x=new f; throw new Test262Error('unexpected '+(x));} catch(f){if ((e instanceof TypeError)!==true) { throw new Test262Error('unexpected' + (e)); }};" = false := by kernel_rfl

theorem wrong_counter : accepted "if (!(String.prototype.at.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.at.hasOwnProperty('length')); }if (String.prototype.at.propertyIsEnumerable('length')) { throw new Test262Error('unexpected' + String.prototype.at.propertyIsEnumerable('length')); }var count=0;for(var key in String.prototype.at){if(key==='length')missed++;}if (count !== 1) { throw new Test262Error('unexpected' + count); }" = false := by kernel_rfl

theorem wrong_loop_key : accepted "if (!(String.prototype.slice.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.slice.hasOwnProperty('length')); }if (String.prototype.slice.propertyIsEnumerable('length')) { throw new Test262Error('unexpected' + String.prototype.slice.propertyIsEnumerable('length')); }var count=0;for(var key in String.prototype.slice){if(key==='name')count++;}if (count !== 1) { throw new Test262Error('unexpected' + count); }" = false := by kernel_rfl

theorem different_iterator : accepted "if (!(String.prototype.slice.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.slice.hasOwnProperty('length')); }if (String.prototype.slice.propertyIsEnumerable('length')) { throw new Test262Error('unexpected' + String.prototype.slice.propertyIsEnumerable('length')); }var count=0;for(var key in String.prototype.substring){if(key==='length')count++;}if (count !== 1) { throw new Test262Error('unexpected' + count); }" = false := by kernel_rfl

theorem unrecognized_helper : accepted "if (!(Math.abs.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + Math.abs.hasOwnProperty('length')); }var old=Math.abs.length; verifyNotWritable(Math.abs, 'length', null, function(){return 'fresh';});if (Math.abs.length !== old) { throw new Test262Error('unexpected' + Math.abs.length); }" = false := by kernel_rfl

theorem unchecked_tail : accepted "if (!(Math.min.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + Math.min.hasOwnProperty('length')); }if (Math.min.length !== 2) { throw new Test262Error('unexpected' + Math.min.length); }ignored();" = false := by kernel_rfl

theorem caught_line : accepted "var f=Math.min; try {var x=new f; throw new Test262Error('unexpected '+(x));} catch(e){if(e instanceof Test262Error)throw\n e;};" = false := by kernel_rfl

theorem suffixed : accepted "var f=Array.prototype.slice; try {var x=new f; throw new Test262Error('unexpected '+(x));} catch(e){if(e instanceof Test262Error)throw e;};more();" = false := by kernel_rfl

theorem throws_alias_mismatch : accepted "var f=Math.sin;assert.throws(TypeError,function(){new g;});" = false := by kernel_rfl

theorem throws_alias_shadow : accepted "var TypeError=Math.floor;assert.throws(TypeError,function(){new TypeError;});" = false := by kernel_rfl

theorem throws_wrong_class : accepted "var f=Math.floor;assert.throws(RangeError,function(){new f;});" = false := by kernel_rfl

theorem throws_intervening : accepted "var f=Math.floor;assert.throws(TypeError,function(){new f;other();});" = false := by kernel_rfl

theorem throws_argument : accepted "var f=Math.sin;assert.throws(TypeError,function(){new f(fail());});" = false := by kernel_rfl

theorem delete_short_tail : accepted "assert(!!Math.ceil.hasOwnProperty('length'));assert(!!delete Math.ceil.length);next();" = false := by kernel_rfl

theorem delete_short_other : accepted "assert(!!Math.ceil.hasOwnProperty('length'));assert(!!delete Math.floor.length);" = false := by kernel_rfl

end JsProof.Test262.MethodTraits.Boundary

#print axioms JsProof.Test262.MethodTraits.Boundary.different_key
#print axioms JsProof.Test262.MethodTraits.Boundary.swapped
#print axioms JsProof.Test262.MethodTraits.Boundary.shadow
#print axioms JsProof.Test262.MethodTraits.Boundary.wrong_alias
#print axioms JsProof.Test262.MethodTraits.Boundary.catch_shadow
#print axioms JsProof.Test262.MethodTraits.Boundary.wrong_counter
#print axioms JsProof.Test262.MethodTraits.Boundary.wrong_loop_key
#print axioms JsProof.Test262.MethodTraits.Boundary.different_iterator
#print axioms JsProof.Test262.MethodTraits.Boundary.unrecognized_helper
#print axioms JsProof.Test262.MethodTraits.Boundary.unchecked_tail
#print axioms JsProof.Test262.MethodTraits.Boundary.caught_line
#print axioms JsProof.Test262.MethodTraits.Boundary.suffixed
#print axioms JsProof.Test262.MethodTraits.Boundary.throws_alias_mismatch
#print axioms JsProof.Test262.MethodTraits.Boundary.throws_alias_shadow
#print axioms JsProof.Test262.MethodTraits.Boundary.throws_wrong_class
#print axioms JsProof.Test262.MethodTraits.Boundary.throws_intervening
#print axioms JsProof.Test262.MethodTraits.Boundary.throws_argument
#print axioms JsProof.Test262.MethodTraits.Boundary.delete_short_tail
#print axioms JsProof.Test262.MethodTraits.Boundary.delete_short_other
