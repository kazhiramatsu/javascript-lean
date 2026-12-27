import Test262Inherited
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.InheritedScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem ordinaryPrototype : accepted "foo.prototype={};function foo(){}var f=new foo();" = false := by kernel_rfl

theorem primitivePrototype : accepted "foo.prototype=null;function foo(){}var f=new foo();" = false := by kernel_rfl

theorem proxyPrototype : accepted "foo.prototype=new Proxy([], {});function foo(){}var f=new foo();" = false := by kernel_rfl

theorem missingHoist : accepted "foo.prototype=[1];var f=new foo();" = false := by kernel_rfl

theorem unexpectedFormal : accepted "foo.prototype=[1];function foo(x){}var f=new foo();" = false := by kernel_rfl

theorem wrongConstructor : accepted "foo.prototype=[1];function foo(){}var f=new bar();" = false := by kernel_rfl

theorem constructorBody : accepted "foo.prototype=[1];function foo(){this.length=1;}var f=new foo();" = false := by kernel_rfl

theorem constructorArgument : accepted "foo.prototype=[1];function foo(){}var f=new foo(1);" = false := by kernel_rfl

theorem secondConstructor : accepted "foo.prototype=[1];function foo(){}var f=new foo();function foo(){}" = false := by kernel_rfl

theorem secondPrototype : accepted "foo.prototype=[1];function foo(){}var f=new foo();foo.prototype=[2];" = false := by kernel_rfl

theorem shadowMethod : accepted "foo.prototype=[1];function foo(){}var f=new foo();f.map=cb;" = false := by kernel_rfl

theorem speciesMutation : accepted "foo.prototype=[1];function foo(){}var f=new foo();f.constructor=cb;" = false := by kernel_rfl

theorem otherReceiver : accepted "foo.prototype=[1];function foo(){}var f=new foo();[1].every(cb);" = false := by kernel_rfl

theorem explicitReceiver : accepted "foo.prototype=[1];function foo(){}var f=new foo();f.every.call([],cb);" = false := by kernel_rfl

theorem nestedInvocation : accepted "foo.prototype=[1];function foo(){}var f=new foo();assert.sameValue(f.every(cb),f.some(cb));" = false := by kernel_rfl

theorem skippedTail : accepted "foo.prototype=[1];function foo(){}var f=new foo();f.every(cb);unknown();" = false := by kernel_rfl

theorem brokenReturn : accepted "foo.prototype=[1];function foo(){}var f=new foo();function cb(x){if(x)return\ntrue;}" = false := by kernel_rfl

theorem aliasConstructor : accepted "foo.prototype=[1];function foo(){}var f=new foo();var o=foo;" = false := by kernel_rfl

end JsProof.Test262.InheritedScripts.Boundary

#print axioms JsProof.Test262.InheritedScripts.Boundary.ordinaryPrototype
#print axioms JsProof.Test262.InheritedScripts.Boundary.primitivePrototype
#print axioms JsProof.Test262.InheritedScripts.Boundary.proxyPrototype
#print axioms JsProof.Test262.InheritedScripts.Boundary.missingHoist
#print axioms JsProof.Test262.InheritedScripts.Boundary.unexpectedFormal
#print axioms JsProof.Test262.InheritedScripts.Boundary.wrongConstructor
#print axioms JsProof.Test262.InheritedScripts.Boundary.constructorBody
#print axioms JsProof.Test262.InheritedScripts.Boundary.constructorArgument
#print axioms JsProof.Test262.InheritedScripts.Boundary.secondConstructor
#print axioms JsProof.Test262.InheritedScripts.Boundary.secondPrototype
#print axioms JsProof.Test262.InheritedScripts.Boundary.shadowMethod
#print axioms JsProof.Test262.InheritedScripts.Boundary.speciesMutation
#print axioms JsProof.Test262.InheritedScripts.Boundary.otherReceiver
#print axioms JsProof.Test262.InheritedScripts.Boundary.explicitReceiver
#print axioms JsProof.Test262.InheritedScripts.Boundary.nestedInvocation
#print axioms JsProof.Test262.InheritedScripts.Boundary.skippedTail
#print axioms JsProof.Test262.InheritedScripts.Boundary.brokenReturn
#print axioms JsProof.Test262.InheritedScripts.Boundary.aliasConstructor
