import Test262SmClassDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassDirect.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : result true (.statics [⟨"X",false,true⟩]) = .normal (GeneratorMeta.str "use strict") := by kernel_rfl
example : result false (.statics [⟨"Y",true,false⟩]) = .normal .undef := by kernel_rfl
example : selects true (.quoted (GeneratorMeta.ascii "constructor")) = false := classification.2.2.2 _

example : inspect "class M{constructor(){}} assert.throws(TypeError,M);class L extends M{constructor(){}}assert.throws(TypeError,L);assert.throws(TypeError,class{constructor(){}});assert.throws(TypeError,class extends M{constructor(){}});assert.throws(TypeError,class J{constructor(){}});assert.throws(TypeError,class K extends M{constructor(){}});" = some true := by kernel_rfl
example : inspect "class Parent{constructor(){}} class Son extends Parent{}var o=new Son();assert.sameValue(o.constructor.name,'Son');" = some true := by kernel_rfl
example : inspect "class B{'constructor'(){return {};}} assert.sameValue(new B() instanceof B,false); class C extends class{}{'constructor'(){ return {} }} assert.sameValue(new C() instanceof C,false);" = some true := by kernel_rfl
example : inspect "class S {constructor(){} static constructor(){}} class T extends null{static constructor(){}; constructor(){};}" = some true := by kernel_rfl
example : inspect "class Parent{constructor(){}} class Son extends Parent{}var o=new Son();assert.sameValue(o.constructor.name,'Parent');" = some false := by kernel_rfl
example : inspect "class B{'constructor'(){return {};}} assert.sameValue(new B() instanceof B,true); class C extends class{}{'constructor'(){ return {} }} assert.sameValue(new C() instanceof C,false);" = some false := by kernel_rfl
example : inspect "class B{'constructor'(){return {};}} assert.sameValue(new B() instanceof B,false); class C extends class{}{'constructor'(){ return {} }} assert.sameValue(new C() instanceof C,true);" = some false := by kernel_rfl
example : inspect "class M{constructor(){}} assert.throws(TypeError,M);class L extends M{constructor(){}}assert.throws(TypeError,M);assert.throws(TypeError,class{constructor(){}});assert.throws(TypeError,class extends M{constructor(){}});assert.throws(TypeError,class J{constructor(){}});assert.throws(TypeError,class K extends M{constructor(){}});" = none := by kernel_rfl
example : inspect "class M{constructor(){}} assert.throws(TypeError,M);class L extends M{constructor(){}}assert.throws(TypeError,L);assert.throws(TypeError,class{constructor(){}});assert.throws(TypeError,class extends M{constructor(){}});assert.throws(TypeError,class J{constructor(){}});assert.throws(TypeError,class M extends M{constructor(){}});" = none := by kernel_rfl
example : inspect "class B{['constructor'](){return {};}} assert.sameValue(new B() instanceof B,false); class C extends class{}{'constructor'(){ return {} }} assert.sameValue(new C() instanceof C,false);" = none := by kernel_rfl
example : inspect "class B{'constructor'(){return\n{};}} assert.sameValue(new B() instanceof B,false); class C extends class{}{'constructor'(){ return {} }} assert.sameValue(new C() instanceof C,false);" = none := by kernel_rfl
example : inspect "class S {constructor(){} static constructor(){}} class S extends null{static constructor(){}; constructor(){};}" = none := by kernel_rfl
example : inspect "class S {constructor(){} constructor(){}} class T extends null{static constructor(){}; constructor(){};}" = none := by kernel_rfl
example : inspect "class Parent{constructor(){}} class Son extends Parent{}var o=new Son();assert.sameValue(o.constructor.name,'Son'); 0;" = none := by kernel_rfl

end JsProof.Test262.SmClassDirect.Tests

#print axioms JsProof.Test262.SmClassDirect.lex
#print axioms JsProof.Test262.SmClassDirect.Pair
#print axioms JsProof.Test262.SmClassDirect.Program
#print axioms JsProof.Test262.SmClassDirect.accept
#print axioms JsProof.Test262.SmClassDirect.declaration
#print axioms JsProof.Test262.SmClassDirect.body
#print axioms JsProof.Test262.SmClassDirect.same
#print axioms JsProof.Test262.SmClassDirect.report
#print axioms JsProof.Test262.SmClassDirect.rejected
#print axioms JsProof.Test262.SmClassDirect.named
#print axioms JsProof.Test262.SmClassDirect.expression
#print axioms JsProof.Test262.SmClassDirect.noCall
#print axioms JsProof.Test262.SmClassDirect.viaDefault
#print axioms JsProof.Test262.SmClassDirect.returned
#print axioms JsProof.Test262.SmClassDirect.objectReturn
#print axioms JsProof.Test262.SmClassDirect.constructor
#print axioms JsProof.Test262.SmClassDirect.row
#print axioms JsProof.Test262.SmClassDirect.rest
#print axioms JsProof.Test262.SmClassDirect.parse
#print axioms JsProof.Test262.SmClassDirect.Continuation
#print axioms JsProof.Test262.SmClassDirect.prepare
#print axioms JsProof.Test262.SmClassDirect.enter
#print axioms JsProof.Test262.SmClassDirect.classOps
#print axioms JsProof.Test262.SmClassDirect.blocked
#print axioms JsProof.Test262.SmClassDirect.Direct
#print axioms JsProof.Test262.SmClassDirect.direct
#print axioms JsProof.Test262.SmClassDirect.parent
#print axioms JsProof.Test262.SmClassDirect.first
#print axioms JsProof.Test262.SmClassDirect.rootPair
#print axioms JsProof.Test262.SmClassDirect.add
#print axioms JsProof.Test262.SmClassDirect.sub
#print axioms JsProof.Test262.SmClassDirect.Six
#print axioms JsProof.Test262.SmClassDirect.denied
#print axioms JsProof.Test262.SmClassDirect.implicitPlan
#print axioms JsProof.Test262.SmClassDirect.born
#print axioms JsProof.Test262.SmClassDirect.Forwarded
#print axioms JsProof.Test262.SmClassDirect.derived_name
#print axioms JsProof.Test262.SmClassDirect.object
#print axioms JsProof.Test262.SmClassDirect.returnsObject
#print axioms JsProof.Test262.SmClassDirect.has
#print axioms JsProof.Test262.SmClassDirect.returnedBase
#print axioms JsProof.Test262.SmClassDirect.anonymous
#print axioms JsProof.Test262.SmClassDirect.child
#print axioms JsProof.Test262.SmClassDirect.returnedChild
#print axioms JsProof.Test262.SmClassDirect.Returned
#print axioms JsProof.Test262.SmClassDirect.returned_object
#print axioms JsProof.Test262.SmClassDirect.Spelling
#print axioms JsProof.Test262.SmClassDirect.selects
#print axioms JsProof.Test262.SmClassDirect.classification
#print axioms JsProof.Test262.SmClassDirect.elements
#print axioms JsProof.Test262.SmClassDirect.marked
#print axioms JsProof.Test262.SmClassDirect.distinguish
#print axioms JsProof.Test262.SmClassDirect.Pair.parent
#print axioms JsProof.Test262.SmClassDirect.Pair.built
#print axioms JsProof.Test262.SmClassDirect.method
#print axioms JsProof.Test262.SmClassDirect.Pair.withMethod
#print axioms JsProof.Test262.SmClassDirect.Pair.function
#print axioms JsProof.Test262.SmClassDirect.Pair.install
#print axioms JsProof.Test262.SmClassDirect.Installed
#print axioms JsProof.Test262.SmClassDirect.installed
#print axioms JsProof.Test262.SmClassDirect.Sequential
#print axioms JsProof.Test262.SmClassDirect.sequence
#print axioms JsProof.Test262.SmClassDirect.finalValue
#print axioms JsProof.Test262.SmClassDirect.result
#print axioms JsProof.Test262.SmClassDirect.declarations
#print axioms JsProof.Test262.SmClassDirect.approved
#print axioms JsProof.Test262.SmClassDirect.Runs
#print axioms JsProof.Test262.SmClassDirect.approved_iff
#print axioms JsProof.Test262.SmClassDirect.Pass
#print axioms JsProof.Test262.SmClassDirect.verified
#print axioms JsProof.Test262.SmClassDirect.Pass.replay
