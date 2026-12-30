import Test262ClassEntry
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ClassEntry.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class C{constructor(){assert.throws(ReferenceError,function(){/* unresolved */nonExistingBinding=42;});}}new C();" = some true := by kernel_rfl
example : inspect "function B(){} B.prototype={constructor:B,set m(v){throw Error();}};class C extends B{m(){return 65535;}} assert.sameValue(new C().m(),65535,'own');" = some true := by kernel_rfl
example : inspect "class A{constructor(){super.toString();}dontDoThis(){super.makeBugs=17;}}assert.sameValue(typeof A,'function');var a=new A();a.dontDoThis();assert.sameValue(a.makeBugs,17);" = some true := by kernel_rfl
example : inspect "class C{constructor(){assert.throws(TypeError,function(){/* unresolved */nonExistingBinding=42;});}}new C();" = none := by kernel_rfl
example : inspect "class C{constructor(){assert.throws(ReferenceError,function(){/* unresolved */C=42;});}}new C();" = none := by kernel_rfl
example : inspect "function B(){} B.prototype={constructor:B,set m(v){throw Error();}};class C extends B{m(){return 65536;}} assert.sameValue(new C().m(),65535,'own');" = none := by kernel_rfl
example : inspect "function B(){} B.prototype={constructor:B,set m(v){throw Error();}};class C extends B{m(){return 42;}} assert.sameValue(new C().m(),65535,'own');" = some false := by kernel_rfl
example : inspect "function B(){} B.prototype={constructor:B,set m(v){throw\nError();}};class C extends B{m(){return 65535;}} assert.sameValue(new C().m(),65535,'own');" = none := by kernel_rfl
example : inspect "function B(){} B.prototype={constructor:B,set m(v){throw Error();}};class C extends B{m(){return/*\n*/65535;}} assert.sameValue(new C().m(),65535,'own');" = none := by kernel_rfl
example : inspect "function B(){} B.prototype={constructor:B,set m(){throw Error();}};class C extends B{m(){return 65535;}} assert.sameValue(new C().m(),65535,'own');" = none := by kernel_rfl
example : inspect "class A{constructor(){super.toString();}dontDoThis(){this.makeBugs=17;}}assert.sameValue(typeof A,'function');var a=new A();a.dontDoThis();assert.sameValue(a.makeBugs,17);" = none := by kernel_rfl
example : inspect "class A{constructor(){super.toString();}dontDoThis(){super.makeBugs=17;}}assert.sameValue(typeof A,'object');var a=new A();a.dontDoThis();assert.sameValue(a.makeBugs,17);" = some false := by kernel_rfl
example : inspect "class A{constructor(){super.toString();}dontDoThis(){super.makeBugs=17;}}assert.sameValue(typeof A,'function');var a=new A();a.dontDoThis();assert.sameValue(a.makeBugs,18);" = some false := by kernel_rfl
example : inspect "class A{constructor(){super.toString();}dontDoThis(){super.makeBugs=17;}}assert.sameValue(typeof A,'function');var a=new A();a.dontDoThis();assert.sameValue(a.makeBugs,17);a.makeBugs;" = none := by kernel_rfl

end JsProof.Test262.ClassEntry.Tests

#print axioms JsProof.Test262.ClassEntry.Strict.name
#print axioms JsProof.Test262.ClassEntry.Strict.missing
#print axioms JsProof.Test262.ClassEntry.Strict.errorProto
#print axioms JsProof.Test262.ClassEntry.Strict.refProto
#print axioms JsProof.Test262.ClassEntry.Strict.errorCtor
#print axioms JsProof.Test262.ClassEntry.Strict.refCtor
#print axioms JsProof.Test262.ClassEntry.Strict.globalWithError
#print axioms JsProof.Test262.ClassEntry.Strict.begin
#print axioms JsProof.Test262.ClassEntry.Strict.ready
#print axioms JsProof.Test262.ClassEntry.Strict.receiver
#print axioms JsProof.Test262.ClassEntry.Strict.before
#print axioms JsProof.Test262.ClassEntry.Strict.exception
#print axioms JsProof.Test262.ClassEntry.Strict.after
#print axioms JsProof.Test262.ClassEntry.Strict.context
#print axioms JsProof.Test262.ClassEntry.Strict.scope
#print axioms JsProof.Test262.ClassEntry.Strict.rhs
#print axioms JsProof.Test262.ClassEntry.Strict.target
#print axioms JsProof.Test262.ClassEntry.Strict.world
#print axioms JsProof.Test262.ClassEntry.Strict.handler
#print axioms JsProof.Test262.ClassEntry.Strict.body
#print axioms JsProof.Test262.ClassEntry.Strict.resolve
#print axioms JsProof.Test262.ClassEntry.Strict.failure
#print axioms JsProof.Test262.ClassEntry.Strict.loose
#print axioms JsProof.Test262.ClassEntry.Strict.sloppy
#print axioms JsProof.Test262.ClassEntry.Strict.Observed
#print axioms JsProof.Test262.ClassEntry.Strict.observed
#print axioms JsProof.Test262.ClassEntry.Define.baseName
#print axioms JsProof.Test262.ClassEntry.Define.prop
#print axioms JsProof.Test262.ClassEntry.Define.method
#print axioms JsProof.Test262.ClassEntry.Define.rootError
#print axioms JsProof.Test262.ClassEntry.Define.init
#print axioms JsProof.Test262.ClassEntry.Define.declaration
#print axioms JsProof.Test262.ClassEntry.Define.boundRoot
#print axioms JsProof.Test262.ClassEntry.Define.bound
#print axioms JsProof.Test262.ClassEntry.Define.setter
#print axioms JsProof.Test262.ClassEntry.Define.literal
#print axioms JsProof.Test262.ClassEntry.Define.pair
#print axioms JsProof.Test262.ClassEntry.Define.rewritten
#print axioms JsProof.Test262.ClassEntry.Define.base
#print axioms JsProof.Test262.ClassEntry.Define.ready
#print axioms JsProof.Test262.ClassEntry.Define.prepared
#print axioms JsProof.Test262.ClassEntry.Define.baseProto
#print axioms JsProof.Test262.ClassEntry.Define.defined
#print axioms JsProof.Test262.ClassEntry.Define.child
#print axioms JsProof.Test262.ClassEntry.Define.self
#print axioms JsProof.Test262.ClassEntry.Define.object
#print axioms JsProof.Test262.ClassEntry.Define.done
#print axioms JsProof.Test262.ClassEntry.Define.entry
#print axioms JsProof.Test262.ClassEntry.Define.invoke
#print axioms JsProof.Test262.ClassEntry.Define.assign
#print axioms JsProof.Test262.ClassEntry.Define.raised
#print axioms JsProof.Test262.ClassEntry.Define.assignment_differs
#print axioms JsProof.Test262.ClassEntry.Define.result
#print axioms JsProof.Test262.ClassEntry.Define.Observed
#print axioms JsProof.Test262.ClassEntry.Define.observed
#print axioms JsProof.Test262.ClassEntry.Write.slot
#print axioms JsProof.Test262.ClassEntry.Write.id
#print axioms JsProof.Test262.ClassEntry.Write.name
#print axioms JsProof.Test262.ClassEntry.Write.rootProto
#print axioms JsProof.Test262.ClassEntry.Write.begin
#print axioms JsProof.Test262.ClassEntry.Write.declared
#print axioms JsProof.Test262.ClassEntry.Write.shell
#print axioms JsProof.Test262.ClassEntry.Write.prepared
#print axioms JsProof.Test262.ClassEntry.Write.prototype
#print axioms JsProof.Test262.ClassEntry.Write.ready
#print axioms JsProof.Test262.ClassEntry.Write.realm
#print axioms JsProof.Test262.ClassEntry.Write.self
#print axioms JsProof.Test262.ClassEntry.Write.object
#print axioms JsProof.Test262.ClassEntry.Write.born
#print axioms JsProof.Test262.ClassEntry.Write.loaded
#print axioms JsProof.Test262.ClassEntry.Write.completed
#print axioms JsProof.Test262.ClassEntry.Write.hooks
#print axioms JsProof.Test262.ClassEntry.Write.ops
#print axioms JsProof.Test262.ClassEntry.Write.call
#print axioms JsProof.Test262.ClassEntry.Write.term
#print axioms JsProof.Test262.ClassEntry.Write.body
#print axioms JsProof.Test262.ClassEntry.Write.Construction
#print axioms JsProof.Test262.ClassEntry.Write.constructed
#print axioms JsProof.Test262.ClassEntry.Write.action
#print axioms JsProof.Test262.ClassEntry.Write.Effect
#print axioms JsProof.Test262.ClassEntry.Write.effect
#print axioms JsProof.Test262.ClassEntry.lex
#print axioms JsProof.Test262.ClassEntry.Program
#print axioms JsProof.Test262.ClassEntry.integer
#print axioms JsProof.Test262.ClassEntry.strictCode
#print axioms JsProof.Test262.ClassEntry.defineCode
#print axioms JsProof.Test262.ClassEntry.writeCode
#print axioms JsProof.Test262.ClassEntry.parse
#print axioms JsProof.Test262.ClassEntry.approved
#print axioms JsProof.Test262.ClassEntry.Effects
#print axioms JsProof.Test262.ClassEntry.Observed
#print axioms JsProof.Test262.ClassEntry.evaluated
#print axioms JsProof.Test262.ClassEntry.Pass
#print axioms JsProof.Test262.ClassEntry.verified
#print axioms JsProof.Test262.ClassEntry.Pass.replay
