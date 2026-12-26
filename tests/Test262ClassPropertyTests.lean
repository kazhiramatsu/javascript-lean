import Test262Reflexivity
import Test262ClassPropertyLaws

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Classes.WithProperties.Tests


private def accepts (source : String) : Bool := Id.run do
  let .ok ts := lexAll source | return false
  let some p := WithProperties.parse ts | return false
  return !p.statements.isEmpty && p.check

private def simple : String :=
  "class C { m(){return 2;} } let c = new C(); "

private def probe : String :=
  "verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});"

theorem deleted_method :
    accepts (simple ++ probe ++ "assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m'));") =
      true := by kernel_rfl

theorem deleted_not_callable :
    accepts (simple ++ probe ++ "assert.sameValue(c.m(),2);") = false := by kernel_rfl

theorem inherited_exposed :
    accepts ("class A { #x=1; m(){return this.#x;} } class C extends A { #x=2; m(){return this.#x;} } " ++
      "let c=new C(); assert.sameValue(c.m(),2); " ++ probe ++
      "assert.sameValue(c.m,A.prototype.m); assert.sameValue(c.m(),1);") = true := by kernel_rfl

theorem alternate_trial :
    accepts "class C {x='unlikelyValue';} let c=new C(); verifyProperty(c,'x',{value:'unlikelyValue',enumerable:true,configurable:true,writable:true}); assert(!Object.prototype.hasOwnProperty.call(c,'x'));" =
      true := by kernel_rfl

theorem private_unchanged :
    accepts ("class C { #x=5; m(){return 1;} f(){return this.#x;} } let c = new C(); " ++
      probe ++ "assert.sameValue(c.f(),5);") = true := by kernel_rfl

theorem method_identity :
    accepts ("class A {m(){return 2;}} " ++ simple ++
      "assert.sameValue(c.m,A.prototype.m);" ++ probe) = false := by kernel_rfl

theorem no_fabricated_exception :
    accepts (simple ++ probe ++ "assert.throws(TypeError, function(){ c.m(); });") = false := by kernel_rfl

#guard !accepts (simple ++ "assert.sameValue(c.m(),2);")
#guard !accepts (simple ++ "verifyProperty(C.prototype,'m',{enumerable:true,configurable:true,writable:true});")
#guard !accepts (simple ++ "verifyProperty(C.prototype,'m',{enumerable:false,configurable:false,writable:true});")
#guard !accepts (simple ++ "verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:false});")
#guard !accepts (simple ++ "verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true},{restore:true});")
#guard !accepts (simple ++ "verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,unknown:true});")
#guard !accepts (simple ++ "verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,value:2});")
#guard !accepts (simple ++ "verifyProperty(c,'m',{enumerable:false,configurable:true,writable:true});")
#guard !accepts (simple ++ probe ++ probe)
#guard !accepts (simple ++ probe ++ "c.m=4;")
#guard !accepts (simple ++ probe ++ "c.newKey=1;")
#guard !accepts (simple ++ probe ++ "assert(!Object.prototype.hasOwnProperty.call(C,'length'));")
#guard !accepts (simple ++ probe ++ "assert(!Object.prototype.hasOwnProperty.call(C,'name'));")
#guard !accepts ("var verifyProperty; " ++ simple ++ probe)
#guard !accepts (simple ++ "var verifyProperty = new C(); " ++ probe)
#guard !accepts (simple ++ probe ++ "function verifyProperty(){}")
#guard !accepts (simple ++ probe ++ "sideEffect();")
#guard !accepts "class C {x='original';} let c=new C(); verifyProperty(c,'x',{value:'other',enumerable:true,configurable:true,writable:true});"
#guard !accepts "class C {#x='abc';} let c=new C(); verifyProperty(c,'#x',{value:'abc',enumerable:true,configurable:true,writable:true});"
#guard !accepts "class C {x=1;} let c=new C(); verifyProperty(c,'x',{value:1,enumerable:true,configurable:true,writable:true});"
#guard !accepts "class C {get x(){return 1;}} let c=new C(); verifyProperty(c,'x',{enumerable:false,configurable:true,writable:true});"

end JsProof.Test262.Classes.WithProperties.Tests

#print axioms JsProof.Test262.Classes.WithProperties.Target
#print axioms JsProof.Test262.Classes.WithProperties.Target.id
#print axioms JsProof.Test262.Classes.WithProperties.Request
#print axioms JsProof.Test262.Classes.WithProperties.Request.matches
#print axioms JsProof.Test262.Classes.WithProperties.trial
#print axioms JsProof.Test262.Classes.WithProperties.trial_different
#print axioms JsProof.Test262.Classes.WithProperties.trip
#print axioms JsProof.Test262.Classes.WithProperties.Probe
#print axioms JsProof.Test262.Classes.WithProperties.Probe.hidden
#print axioms JsProof.Test262.Classes.WithProperties.trip_probe
#print axioms JsProof.Test262.Classes.WithProperties.verify
#print axioms JsProof.Test262.Classes.WithProperties.Verified
#print axioms JsProof.Test262.Classes.WithProperties.verify_sound
#print axioms JsProof.Test262.Classes.WithProperties.Verified.deleted
#print axioms JsProof.Test262.Classes.WithProperties.Reference
#print axioms JsProof.Test262.Classes.WithProperties.Right
#print axioms JsProof.Test262.Classes.WithProperties.Step
#print axioms JsProof.Test262.Classes.WithProperties.Script
#print axioms JsProof.Test262.Classes.WithProperties.parse
#print axioms JsProof.Test262.Classes.WithProperties.Reference.read
#print axioms JsProof.Test262.Classes.WithProperties.Reference.Reads
#print axioms JsProof.Test262.Classes.WithProperties.Reference.reads
#print axioms JsProof.Test262.Classes.WithProperties.Right.eval
#print axioms JsProof.Test262.Classes.WithProperties.Right.Yields
#print axioms JsProof.Test262.Classes.WithProperties.Right.yields
#print axioms JsProof.Test262.Classes.WithProperties.Reference.write
#print axioms JsProof.Test262.Classes.WithProperties.Reference.Writes
#print axioms JsProof.Test262.Classes.WithProperties.Reference.writes
#print axioms JsProof.Test262.Classes.WithProperties.Executes
#print axioms JsProof.Test262.Classes.WithProperties.advance
#print axioms JsProof.Test262.Classes.WithProperties.advance_sound
#print axioms JsProof.Test262.Classes.WithProperties.Completes
#print axioms JsProof.Test262.Classes.WithProperties.execute
#print axioms JsProof.Test262.Classes.WithProperties.execute_sound
#print axioms JsProof.Test262.Classes.WithProperties.Script.run
#print axioms JsProof.Test262.Classes.WithProperties.Script.success
#print axioms JsProof.Test262.Classes.WithProperties.Script.run_sound
#print axioms JsProof.Test262.Classes.WithProperties.Script.check
#print axioms JsProof.Test262.Classes.WithProperties.Pass
#print axioms JsProof.Test262.Classes.WithProperties.pass
#print axioms JsProof.Test262.Classes.WithProperties.Probe.deterministic
#print axioms JsProof.Test262.Classes.WithProperties.Probe.state
#print axioms JsProof.Test262.Classes.WithProperties.trip_preserves_other
#print axioms JsProof.Test262.Classes.WithProperties.trip_preserves_target
#print axioms JsProof.Test262.Classes.WithProperties.Verified.reveals
#print axioms JsProof.Test262.Classes.WithProperties.Completes.after_probe
#print axioms JsProof.Test262.Classes.WithProperties.Completes.more
#print axioms JsProof.Test262.Classes.WithProperties.Script.more
#print axioms JsProof.Test262.Classes.WithProperties.Tests.deleted_method
#print axioms JsProof.Test262.Classes.WithProperties.Tests.deleted_not_callable
#print axioms JsProof.Test262.Classes.WithProperties.Tests.inherited_exposed
#print axioms JsProof.Test262.Classes.WithProperties.Tests.alternate_trial
#print axioms JsProof.Test262.Classes.WithProperties.Tests.private_unchanged
#print axioms JsProof.Test262.Classes.WithProperties.Tests.method_identity
#print axioms JsProof.Test262.Classes.WithProperties.Tests.no_fabricated_exception
