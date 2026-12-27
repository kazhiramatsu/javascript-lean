import Test262ErrorFamilyFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ErrorFamily.lexAll
#print axioms JsProof.Test262.ErrorFamily.parse
#print axioms JsProof.Test262.ErrorFamily.initial
#print axioms JsProof.Test262.ErrorFamily.World.subclass
#print axioms JsProof.Test262.ErrorFamily.World.build
#print axioms JsProof.Test262.ErrorFamily.World.invoke
#print axioms JsProof.Test262.ErrorFamily.World.customize
#print axioms JsProof.Test262.ErrorFamily.World.objectString
#print axioms JsProof.Test262.ErrorFamily.World.verify
#print axioms JsProof.Test262.ErrorFamily.World.testCtor
#print axioms JsProof.Test262.ErrorFamily.World.inspect
#print axioms JsProof.Test262.ErrorFamily.Term.eval
#print axioms JsProof.Test262.ErrorFamily.Step
#print axioms JsProof.Test262.ErrorFamily.Ran
#print axioms JsProof.Test262.ErrorFamily.Program.run
#print axioms JsProof.Test262.ErrorFamily.Program.check
#print axioms JsProof.Test262.ErrorFamily.Pass
#print axioms JsProof.Test262.ErrorFamily.read_name
#print axioms JsProof.Test262.ErrorFamily.data_get
#print axioms JsProof.Test262.ErrorFamily.valueOK
#print axioms JsProof.Test262.ErrorFamily.verified
#print axioms JsProof.Test262.ErrorFamily.step_iff
#print axioms JsProof.Test262.ErrorFamily.execute_iff
#print axioms JsProof.Test262.ErrorFamily.Ran.unique
#print axioms JsProof.Test262.ErrorFamily.Step.count
#print axioms JsProof.Test262.ErrorFamily.Ran.count
#print axioms JsProof.Test262.ErrorFamily.check_iff
#print axioms JsProof.Test262.ErrorFamily.pass
#print axioms JsProof.Test262.ErrorFamily.graph
#print axioms JsProof.Test262.ErrorFamily.prototype_brand
#print axioms JsProof.Test262.ErrorFamily.fresh_role
#print axioms JsProof.Test262.ErrorFamily.fresh_other
#print axioms JsProof.Test262.ErrorFamily.message_field
#print axioms JsProof.Test262.ErrorFamily.message_defines
#print axioms JsProof.Test262.ErrorFamily.built
#print axioms JsProof.Test262.ErrorFamily.different_instances
#print axioms JsProof.Test262.ErrorFamily.given_read
#print axioms JsProof.Test262.ErrorFamily.inherited_read
#print axioms JsProof.Test262.ErrorFamily.direct_builtin
#print axioms JsProof.Test262.ErrorFamily.call_matches_new
#print axioms JsProof.Test262.ErrorFamily.subclass_graph
#print axioms JsProof.Test262.ErrorFamily.proto_get
#print axioms JsProof.Test262.ErrorFamily.parent_equal
#print axioms JsProof.Test262.ErrorFamily.delegates
#print axioms JsProof.Test262.ErrorFamily.invokes
#print axioms JsProof.Test262.ErrorFamily.customized
#print axioms JsProof.Test262.ErrorFamily.test_ctor

namespace Tests

def accepted (helper : Helpers) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check helper)

-- Successful definitions and assertions.
example : accepted .plain "class Oops extends URIError {} Oops.prototype.message = \"inherited\"; var missing = new Oops(undefined); var own = new Oops(\"\"); assert(!missing.hasOwnProperty(\"message\")); assert.sameValue(missing.message, \"inherited\"); assert(own.hasOwnProperty(\"message\")); assert.sameValue(own.message, \"\");" = true := by kernel_rfl
example : accepted .plain "class Child extends SyntaxError {} var e = new Child; assert.sameValue(Object.getPrototypeOf(Child), SyntaxError); assert.sameValue(Object.getPrototypeOf(Child.prototype), SyntaxError.prototype);assert.sameValue(Child.prototype.constructor, Child); assert.sameValue(Object.getPrototypeOf(e), Child.prototype);" = true := by kernel_rfl
example : accepted .plain "assert.sameValue(Object.prototype.toString.call(new TypeError), \"[object Error]\"); assert.sameValue(Object.prototype.toString.call(TypeError.prototype), \"[object Object]\");" = true := by kernel_rfl
example : accepted .property "class Oops extends Error {} var x = new Oops(\"a\"); verifyProperty(x,\"message\",{value:\"a\",writable:true,enumerable:false,configurable:true});assert(!x.hasOwnProperty(\"message\"));assert.sameValue(x.message,\"\");" = true := by kernel_rfl
example : accepted .ctor "assert.sameValue(isConstructor(ReferenceError), true);new ReferenceError();" = true := by kernel_rfl
example : accepted .ctor "assert.sameValue(isConstructor(Error),true);" = true := by kernel_rfl
example : accepted .property "verifyProperty(Error.prototype, \"constructor\", {enumerable:false,writable:true,configurable:true,value:Error});" = true := by kernel_rfl
example : accepted .plain "class X extends RangeError{} X.prototype.message=\"custom\";var obj = new X(); assert.sameValue(obj.message, \"custom\"); assert.sameValue(obj.name, \"RangeError\");" = true := by kernel_rfl
example : accepted .plain "assert.sameValue(Error(\"x\").message,new Error(\"x\").message);assert(Function.prototype.isPrototypeOf(Error.constructor));" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted .plain "assert(1);" = false := by kernel_rfl
example : accepted .plain "assert(new Error);" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(Error(),new Error());" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(TypeError.prototype,Error.prototype);" = false := by kernel_rfl
example : accepted .plain "class Derived extends EvalError {} assert.sameValue(new Derived().name,\"Derived\");" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(Object.prototype.toString.call(URIError.prototype),\"[object Error]\");" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(new Error(\"\").hasOwnProperty(\"message\"),false);" = false := by kernel_rfl
example : accepted .property "verifyProperty(Error.prototype,\"constructor\",{value:TypeError,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted .property "verifyProperty(SyntaxError,\"prototype\",{writable:true,enumerable:false,configurable:false});" = false := by kernel_rfl
example : accepted .property "var x = Error(\"a\"); verifyProperty(x,\"message\",{value:\"a\",writable:true,enumerable:false,configurable:true}); assert.sameValue(x.message,\"a\");" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted .plain "class Bad extends TypeError {" = false := by kernel_rfl
example : accepted .plain "class A extends URIError{} var A = new A();" = false := by kernel_rfl
example : accepted .plain "class A extends Error {} class A extends Error {}" = false := by kernel_rfl
example : accepted .plain "var x=new TypeError(\"a\" \"b\");" = false := by kernel_rfl
example : accepted .property "verifyProperty(Error,\"name\",{writable:false,enumerable:false,,configurable:true});" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(new Error(,).message, \"\");" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted .plain "var Error = TypeError; assert.sameValue(Error.name,\"TypeError\");" = false := by kernel_rfl
example : accepted .plain "class TypeError extends Error {} assert.sameValue(TypeError.name,\"TypeError\");" = false := by kernel_rfl
example : accepted .plain "class Oops extends Error {} Oops(); assert(true);" = false := by kernel_rfl
example : accepted .plain "class Oops extends Error {} var a = Oops(); assert(true);" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(new Error.message,undefined);" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(Error({toString(){ return \"text\" }}).message,\"text\");" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(Error(\"x\",{cause:0}).cause,0);" = false := by kernel_rfl
example : accepted .plain "class Child extends URIError{} class Grandchild extends Child{} assert.sameValue(new Grandchild().name,\"URIError\");" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(new Error().hasOwnProperty(\"stack\"),true);" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(Error.prototype.hasOwnProperty(\"missing\"),false);" = false := by kernel_rfl
example : accepted .plain "var x=Error(); assert(x instanceof Error);" = false := by kernel_rfl
example : accepted .plain "class Child extends Error{} Child.prototype.message = \"example\"\nassert(true);" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(new AggregateError([]).name,\"AggregateError\");" = false := by kernel_rfl
example : accepted .plain "assert.sameValue(typeof Error, \"function\"); unexplained();" = false := by kernel_rfl
example : accepted .plain "var x=new Error();" = false := by kernel_rfl
example : accepted .property "verifyProperty(Error,\"name\",{writable:false,enumerable:false,configurable:true,configurable:true});" = false := by kernel_rfl

-- A helper may not be inferred from its spelling in the source.
example : accepted .plain "assert(isConstructor(Error));" = false := by kernel_rfl
example : accepted .plain "verifyProperty(TypeError,'prototype',{writable:false,enumerable:false,configurable:false});" = false := by kernel_rfl

end Tests
end JsProof.Test262.ErrorFamily
