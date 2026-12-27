import Test262WrapperConversion
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperConversion.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem unsafe_shadow : accepted "assert(delete Symbol.prototype[Symbol.toPrimitive]); let Object=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,\"valueOf\",{get:()=>{ ++Object; return provider; }}); assert(Object(Symbol())==123);" = false := by kernel_rfl

theorem capture_wrong_site : accepted "const Original=BigInt.prototype.toString; let reads=0; let calls=0; let provider=function(){ ++calls; return Original.call(this) * 2n; }; Object.defineProperty(BigInt.prototype,\"valueOf\",{get:()=>{ ++reads; return provider; }}); assert(Object(1n)==2n);" = false := by kernel_rfl

theorem capture_wrong_reference : accepted "const Label=BigInt.prototype.toString; let loads=0; let passes=0; let emit=function(){ ++passes; return `${Fake.call(this)}Q`; }; Object.defineProperty(BigInt.prototype,\"toString\",{get:()=>{ ++loads; return emit; }}); assert.sameValue(`${Object(2n)}`,\"2Q\");" = false := by kernel_rfl

theorem counter_alias : accepted "assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++reads; return 123; }; Object.defineProperty(Symbol.prototype,\"valueOf\",{get:()=>{ ++reads; return provider; }}); assert(Object(Symbol())==123);" = false := by kernel_rfl

theorem duplicate_name : accepted "assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let reads=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,\"valueOf\",{get:()=>{ ++reads; return provider; }}); assert(Object(Symbol())==123);" = false := by kernel_rfl

theorem unbound_update : accepted "assert(delete Symbol.prototype[Symbol.toPrimitive]); provider=null; assert.throws(TypeError,()=>{+Object(Symbol());});" = false := by kernel_rfl

theorem line_break : accepted "assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return\n123; }; Object.defineProperty(Symbol.prototype,\"valueOf\",{get:()=>{ ++reads; return provider; }}); assert(Object(Symbol())==123);" = false := by kernel_rfl

theorem arrow_break : accepted "assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()\n=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,\"valueOf\",{get:()=>{ ++reads; return provider; }}); assert(Object(Symbol())==123);" = false := by kernel_rfl

theorem wrong_family : accepted "assert(delete Symbol.prototype[Symbol.toPrimitive]); assert.sameValue(+Object(1n),1);" = false := by kernel_rfl

theorem template_missing_brace : accepted "Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.sameValue(`${Object(Symbol())`,\"Symbol()\");" = false := by kernel_rfl

theorem template_computed : accepted "Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.sameValue(`${Object(Symbol())}${extra}`,\"Symbol()\");" = false := by kernel_rfl

theorem absent_tail : accepted "Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.sameValue(`${Object(Symbol())} ,\"Symbol()\");" = false := by kernel_rfl

theorem duplicate_key : accepted "Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.sameValue({\"a\":0,\"a\":1}[Object(Symbol())],1);" = false := by kernel_rfl

theorem prototype_key : accepted "Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.sameValue({\"__proto__\":1}[Object(Symbol())],1);" = false := by kernel_rfl

theorem trailing : accepted "Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.throws(TypeError,()=>{+Object(Symbol());}); extra();" = false := by kernel_rfl

end JsProof.Test262.WrapperConversion.Boundary

#print axioms JsProof.Test262.WrapperConversion.Boundary.unsafe_shadow
#print axioms JsProof.Test262.WrapperConversion.Boundary.capture_wrong_site
#print axioms JsProof.Test262.WrapperConversion.Boundary.capture_wrong_reference
#print axioms JsProof.Test262.WrapperConversion.Boundary.counter_alias
#print axioms JsProof.Test262.WrapperConversion.Boundary.duplicate_name
#print axioms JsProof.Test262.WrapperConversion.Boundary.unbound_update
#print axioms JsProof.Test262.WrapperConversion.Boundary.line_break
#print axioms JsProof.Test262.WrapperConversion.Boundary.arrow_break
#print axioms JsProof.Test262.WrapperConversion.Boundary.wrong_family
#print axioms JsProof.Test262.WrapperConversion.Boundary.template_missing_brace
#print axioms JsProof.Test262.WrapperConversion.Boundary.template_computed
#print axioms JsProof.Test262.WrapperConversion.Boundary.absent_tail
#print axioms JsProof.Test262.WrapperConversion.Boundary.duplicate_key
#print axioms JsProof.Test262.WrapperConversion.Boundary.prototype_key
#print axioms JsProof.Test262.WrapperConversion.Boundary.trailing
