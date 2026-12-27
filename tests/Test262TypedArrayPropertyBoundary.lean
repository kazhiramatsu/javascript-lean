import Test262TypedArrayProperty
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayProperties.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow_TypedArray : accepted "var TypedArray=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_Symbol : accepted "var Symbol=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_Object : accepted "var Object=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_Array : accepted "var Array=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_propertyIsEnumerable : accepted "var propertyIsEnumerable=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_verifyProperty : accepted "var verifyProperty=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_verifyNotEnumerable : accepted "var verifyNotEnumerable=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_verifyConfigurable : accepted "var verifyConfigurable=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_isWritable : accepted "var isWritable=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow___getTypedArrayByteLength : accepted "var __getTypedArrayByteLength=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_arguments : accepted "var arguments=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_assert : accepted "var assert=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow___proto__ : accepted "var __proto__=TypedArray.prototype;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem duplicate : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true,configurable:false});" = false := by kernel_rfl

theorem quoted_duplicate : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true, 'writable':false});" = false := by kernel_rfl

theorem duplicate_value : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true,value:1,value:2});" = false := by kernel_rfl

theorem getter : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true,get:function(){}});" = false := by kernel_rfl

theorem setter : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true,set:undefined});" = false := by kernel_rfl

theorem unknown : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true,extra:false});" = false := by kernel_rfl

theorem computed : accepted "verifyProperty(TypedArray.prototype,'map',{['writable']:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shorthand : accepted "verifyProperty(TypedArray.prototype,'map',{writable,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem missing_writable : accepted "verifyProperty(TypedArray.prototype,'map',{enumerable:false,configurable:true});" = false := by kernel_rfl

theorem missing_hidden : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,configurable:true});" = false := by kernel_rfl

theorem missing_configurable : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false});" = false := by kernel_rfl

theorem non_boolean : accepted "verifyProperty(TypedArray.prototype,'map',{writable:1,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem impure : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true,value:probe()});" = false := by kernel_rfl

theorem elision : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true,,});" = false := by kernel_rfl

theorem post : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});assert.sameValue(1,1);" = false := by kernel_rfl

theorem again : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem early_read : accepted "void 0;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem replaced : accepted "TypedArray.prototype.map=1;verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem bad_receiver : accepted "verifyProperty(Object,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem undeclared_call : accepted "var p=getObj();verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem restore : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true},{restore:true});" = false := by kernel_rfl

theorem dangling : accepted "verifyConfigurable(TypedArray.prototype,'buffer');" = false := by kernel_rfl

theorem partial_pair : accepted "verifyNotEnumerable(TypedArray.prototype,Symbol.toStringTag);" = false := by kernel_rfl

theorem swap : accepted "verifyConfigurable(TypedArray.prototype,'length');verifyNotEnumerable(TypedArray.prototype,'length');" = false := by kernel_rfl

theorem property_effect : accepted "var obj={};verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem extra_argument : accepted "verifyProperty(TypedArray.prototype,'map',{writable:true,enumerable:false,configurable:true},{});" = false := by kernel_rfl

theorem symbol_string : accepted "verifyProperty(TypedArray.prototype,Symbol['iterator'],{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem bad_tag : accepted "verifyProperty(TypedArray.prototype,Symbol.notAKnownSymbol,{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

end JsProof.Test262.TypedArrayProperties.Boundary

#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_TypedArray
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_Symbol
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_Object
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_Array
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_propertyIsEnumerable
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_verifyProperty
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_verifyNotEnumerable
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_verifyConfigurable
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_isWritable
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow___getTypedArrayByteLength
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_arguments
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow_assert
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shadow___proto__
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.duplicate
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.quoted_duplicate
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.duplicate_value
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.getter
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.setter
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.unknown
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.computed
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.shorthand
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.missing_writable
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.missing_hidden
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.missing_configurable
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.non_boolean
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.impure
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.elision
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.post
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.again
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.early_read
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.replaced
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.bad_receiver
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.undeclared_call
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.restore
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.dangling
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.partial_pair
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.swap
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.property_effect
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.extra_argument
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.symbol_string
#print axioms JsProof.Test262.TypedArrayProperties.Boundary.bad_tag
