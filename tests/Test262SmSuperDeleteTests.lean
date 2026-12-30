import Test262SmSuperDelete
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperDelete.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "class A{constructor(){}} class B extends A{constructor(){super()}testDeleteElem(){let sideEffect=0;let key={toString(){sideEffect++;return ''}};assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);}}class C extends A{constructor(){let sideEffect=0;let key={toString(){sideEffect++;return ''}};assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);super();assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);Object.setPrototypeOf(C.prototype,null);assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);return {}}}var d=new B();d.testDeleteElem();new C();" = some true := by kernel_rfl
example : inspect true "class A{constructor(){}} class B extends A{constructor(){super()}testDeleteProp(){delete super.prop}testDeleteElem(){let sideEffect=0;assert.throws(ReferenceError,()=>delete super[sideEffect=17]);assert.sameValue(sideEffect,17)}}var d=new B();assert.throws(ReferenceError,()=>d.testDeleteProp());d.testDeleteElem();var thing1={go(){delete super.toString}};let saved=Object.prototype.toString;assert.throws(ReferenceError,()=>thing1.go());assert.sameValue(Object.prototype.toString,saved);var thing2={go(){delete super.prop}};Object.setPrototypeOf(thing2,new Proxy({},{deleteProperty(value){throw 'boom'}}));assert.throws(ReferenceError,()=>thing2.go());class C extends A{constructor(){Object.setPrototypeOf(C.prototype,null);assert.throws(ReferenceError,()=>delete super.prop);super();assert.throws(ReferenceError,()=>delete super.prop);return {}}}new C()" = some true := by kernel_rfl
example : inspect true "class A{constructor(){}} class B extends A{constructor(){super()}testDeleteElem(){let sideEffect=0;let key={toString(){sideEffect++;return ''}};assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,1);}}class C extends A{constructor(){let sideEffect=0;let key={toString(){sideEffect++;return ''}};assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);super();assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);Object.setPrototypeOf(C.prototype,null);assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);return {}}}var d=new B();d.testDeleteElem();new C();" = some false := by kernel_rfl
example : inspect false "class A{constructor(){}} class B extends A{constructor(){super()}testDeleteProp(){delete super.prop}testDeleteElem(){let sideEffect=0;assert.throws(ReferenceError,()=>delete super[sideEffect=17]);assert.sameValue(sideEffect,18)}}var d=new B();assert.throws(ReferenceError,()=>d.testDeleteProp());d.testDeleteElem();var thing1={go(){delete super.toString}};let saved=Object.prototype.toString;assert.throws(ReferenceError,()=>thing1.go());assert.sameValue(Object.prototype.toString,saved);var thing2={go(){delete super.prop}};Object.setPrototypeOf(thing2,new Proxy({},{deleteProperty(value){throw 'boom'}}));assert.throws(ReferenceError,()=>thing2.go());class C extends A{constructor(){Object.setPrototypeOf(C.prototype,null);assert.throws(ReferenceError,()=>delete super.prop);super();assert.throws(ReferenceError,()=>delete super.prop);return {}}}new C()" = some false := by kernel_rfl
example : inspect false "class A{constructor(){}} class B extends A{constructor(){super()}testDeleteElem(){let sideEffect=0;let key={toString(){sideEffect++;return ''}};assert.throws(ReferenceError,()=>delete super[key.toString()]);assert.sameValue(sideEffect,0);}}class C extends A{constructor(){let sideEffect=0;let key={toString(){sideEffect++;return ''}};assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);super();assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);Object.setPrototypeOf(C.prototype,null);assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);return {}}}var d=new B();d.testDeleteElem();new C();" = none := by kernel_rfl
example : inspect true "class d{constructor(){}} class B extends A{constructor(){super()}testDeleteElem(){let sideEffect=0;let key={toString(){sideEffect++;return ''}};assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);}}class C extends A{constructor(){let sideEffect=0;let key={toString(){sideEffect++;return ''}};assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);super();assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);Object.setPrototypeOf(C.prototype,null);assert.throws(ReferenceError,()=>delete super[key]);assert.sameValue(sideEffect,0);return {}}}var d=new B();d.testDeleteElem();new C();" = none := by kernel_rfl
example : inspect false "class A{constructor(){}} class B extends A{constructor(){super()}testDeleteProp(){delete super.prop}testDeleteElem(){let sideEffect=0;assert.throws(ReferenceError,()=>delete super[sideEffect=17]);assert.sameValue(sideEffect,17)}}var d=new B();assert.throws(ReferenceError,()=>d.testDeleteProp());d.testDeleteElem();var thing1={go(){delete super.toString}};let saved=Object.prototype.toString;assert.throws(ReferenceError,()=>thing1.go());assert.sameValue(Object.prototype.toString,saved);var thing2={go(){delete super.prop}};Object.setPrototypeOf(thing2,new Proxy({},{deleteProperty(value){throw\n'boom'}}));assert.throws(ReferenceError,()=>thing2.go());class C extends A{constructor(){Object.setPrototypeOf(C.prototype,null);assert.throws(ReferenceError,()=>delete super.prop);super();assert.throws(ReferenceError,()=>delete super.prop);return {}}}new C()" = none := by kernel_rfl
example : inspect true "class A{constructor(){}} class B extends A{constructor(){super()}testDeleteProp(){delete super.prop}testDeleteElem(){let sideEffect=0;assert.throws(ReferenceError,()=>delete super[sideEffect=17]);assert.sameValue(sideEffect,17)}}var d=new B();assert.throws(ReferenceError,()=>d.testDeleteProp());d.testDeleteElem();var thing1={go(){delete super.toString}};let saved=Object.prototype.toString;assert.throws(ReferenceError,()=>thing1.go());assert.sameValue(Object.prototype.toString,saved);var thing2={go(){delete super.prop}};Object.setPrototypeOf(thing2,new Proxy({},{deleteProperty(value){throw 'boom'}}));assert.throws(ReferenceError,()=>thing2.go());class C extends A{constructor(){Object.setPrototypeOf(C.prototype,null);assert.throws(ReferenceError,()=>delete super.prop);super();assert.throws(ReferenceError,()=>delete super.prop);return {}}}new C();x()" = none := by kernel_rfl

end JsProof.Test262.SmSuperDelete.Tests

#print axioms JsProof.Test262.SmSuperDelete.lex
#print axioms JsProof.Test262.SmSuperDelete.Claims
#print axioms JsProof.Test262.SmSuperDelete.Program
#print axioms JsProof.Test262.SmSuperDelete.ctor
#print axioms JsProof.Test262.SmSuperDelete.superCall
#print axioms JsProof.Test262.SmSuperDelete.method
#print axioms JsProof.Test262.SmSuperDelete.setNull
#print axioms JsProof.Test262.SmSuperDelete.thrown
#print axioms JsProof.Test262.SmSuperDelete.same
#print axioms JsProof.Test262.SmSuperDelete.endCheck
#print axioms JsProof.Test262.SmSuperDelete.closureEnd
#print axioms JsProof.Test262.SmSuperDelete.extend
#print axioms JsProof.Test262.SmSuperDelete.fresh
#print axioms JsProof.Test262.SmSuperDelete.effect
#print axioms JsProof.Test262.SmSuperDelete.check
#print axioms JsProof.Test262.SmSuperDelete.poisoned
#print axioms JsProof.Test262.SmSuperDelete.byKey
#print axioms JsProof.Test262.SmSuperDelete.newCall
#print axioms JsProof.Test262.SmSuperDelete.firstNew
#print axioms JsProof.Test262.SmSuperDelete.deleteElement
#print axioms JsProof.Test262.SmSuperDelete.element
#print axioms JsProof.Test262.SmSuperDelete.del
#print axioms JsProof.Test262.SmSuperDelete.go
#print axioms JsProof.Test262.SmSuperDelete.replace
#print axioms JsProof.Test262.SmSuperDelete.props
#print axioms JsProof.Test262.SmSuperDelete.parse
#print axioms JsProof.Test262.SmSuperDelete.referenceProto
#print axioms JsProof.Test262.SmSuperDelete.referenceCtor
#print axioms JsProof.Test262.SmSuperDelete.intrinsic
#print axioms JsProof.Test262.SmSuperDelete.error
#print axioms JsProof.Test262.SmSuperDelete.after
#print axioms JsProof.Test262.SmSuperDelete.reference
#print axioms JsProof.Test262.SmSuperDelete.project
#print axioms JsProof.Test262.SmSuperDelete.raise
#print axioms JsProof.Test262.SmSuperDelete.hooks
#print axioms JsProof.Test262.SmSuperDelete.Caught
#print axioms JsProof.Test262.SmSuperDelete.caught
#print axioms JsProof.Test262.SmSuperDelete.missing
#print axioms JsProof.Test262.SmSuperDelete.Unbound
#print axioms JsProof.Test262.SmSuperDelete.unbound
#print axioms JsProof.Test262.SmSuperDelete.Raised
#print axioms JsProof.Test262.SmSuperDelete.raised
#print axioms JsProof.Test262.SmSuperDelete.parent
#print axioms JsProof.Test262.SmSuperDelete.base
#print axioms JsProof.Test262.SmSuperDelete.pair
#print axioms JsProof.Test262.SmSuperDelete.home
#print axioms JsProof.Test262.SmSuperDelete.install
#print axioms JsProof.Test262.SmSuperDelete.Installed
#print axioms JsProof.Test262.SmSuperDelete.installed
#print axioms JsProof.Test262.SmSuperDelete.plan
#print axioms JsProof.Test262.SmSuperDelete.receiver
#print axioms JsProof.Test262.SmSuperDelete.enter
#print axioms JsProof.Test262.SmSuperDelete.Invokes
#print axioms JsProof.Test262.SmSuperDelete.invokes
#print axioms JsProof.Test262.SmSuperDelete.constructor_unaffected
#print axioms JsProof.Test262.SmSuperDelete.counter
#print axioms JsProof.Test262.SmSuperDelete.Seen
#print axioms JsProof.Test262.SmSuperDelete.assign
#print axioms JsProof.Test262.SmSuperDelete.keyObject
#print axioms JsProof.Test262.SmSuperDelete.stack
#print axioms JsProof.Test262.SmSuperDelete.block
#print axioms JsProof.Test262.SmSuperDelete.three
#print axioms JsProof.Test262.SmSuperDelete.converted
#print axioms JsProof.Test262.SmSuperDelete.Probe
#print axioms JsProof.Test262.SmSuperDelete.held
#print axioms JsProof.Test262.SmSuperDelete.probe
#print axioms JsProof.Test262.SmSuperDelete.finishObject
#print axioms JsProof.Test262.SmSuperDelete.returns
#print axioms JsProof.Test262.SmSuperDelete.Finds
#print axioms JsProof.Test262.SmSuperDelete.Finished
#print axioms JsProof.Test262.SmSuperDelete.Called
#print axioms JsProof.Test262.SmSuperDelete.called
#print axioms JsProof.Test262.SmSuperDelete.layout
#print axioms JsProof.Test262.SmSuperDelete.Elem.init
#print axioms JsProof.Test262.SmSuperDelete.Elem.methodHome
#print axioms JsProof.Test262.SmSuperDelete.Elem.both
#print axioms JsProof.Test262.SmSuperDelete.Elem.first
#print axioms JsProof.Test262.SmSuperDelete.Elem.start
#print axioms JsProof.Test262.SmSuperDelete.Elem.pre
#print axioms JsProof.Test262.SmSuperDelete.Elem.bound
#print axioms JsProof.Test262.SmSuperDelete.Elem.detached
#print axioms JsProof.Test262.SmSuperDelete.Elem.Trace
#print axioms JsProof.Test262.SmSuperDelete.Elem.executes
#print axioms JsProof.Test262.SmSuperDelete.Named.one
#print axioms JsProof.Test262.SmSuperDelete.Named.two
#print axioms JsProof.Test262.SmSuperDelete.Named.ctor
#print axioms JsProof.Test262.SmSuperDelete.Named.first
#print axioms JsProof.Test262.SmSuperDelete.Named.temp
#print axioms JsProof.Test262.SmSuperDelete.Named.wrote
#print axioms JsProof.Test262.SmSuperDelete.Named.Method
#print axioms JsProof.Test262.SmSuperDelete.Named.methods
#print axioms JsProof.Test262.SmSuperDelete.Named.literal
#print axioms JsProof.Test262.SmSuperDelete.Named.go
#print axioms JsProof.Test262.SmSuperDelete.Named.thing
#print axioms JsProof.Test262.SmSuperDelete.Named.Literal
#print axioms JsProof.Test262.SmSuperDelete.Named.creates
#print axioms JsProof.Test262.SmSuperDelete.Named.Saved
#print axioms JsProof.Test262.SmSuperDelete.Named.Preserved
#print axioms JsProof.Test262.SmSuperDelete.Named.saved
#print axioms JsProof.Test262.SmSuperDelete.Named.second
#print axioms JsProof.Test262.SmSuperDelete.Named.target
#print axioms JsProof.Test262.SmSuperDelete.Named.handler
#print axioms JsProof.Test262.SmSuperDelete.Named.proposal
#print axioms JsProof.Test262.SmSuperDelete.Named.exotic
#print axioms JsProof.Test262.SmSuperDelete.Named.changed
#print axioms JsProof.Test262.SmSuperDelete.Named.protectedReceiver
#print axioms JsProof.Test262.SmSuperDelete.Named.removal
#print axioms JsProof.Test262.SmSuperDelete.Named.Protected
#print axioms JsProof.Test262.SmSuperDelete.Named.protection
#print axioms JsProof.Test262.SmSuperDelete.Named.pair3
#print axioms JsProof.Test262.SmSuperDelete.Named.detached
#print axioms JsProof.Test262.SmSuperDelete.Named.bound
#print axioms JsProof.Test262.SmSuperDelete.Named.Final
#print axioms JsProof.Test262.SmSuperDelete.Named.finalRun
#print axioms JsProof.Test262.SmSuperDelete.approved
#print axioms JsProof.Test262.SmSuperDelete.Runs
#print axioms JsProof.Test262.SmSuperDelete.approved_iff
#print axioms JsProof.Test262.SmSuperDelete.Pass
#print axioms JsProof.Test262.SmSuperDelete.verified
#print axioms JsProof.Test262.SmSuperDelete.both
#print axioms JsProof.Test262.SmSuperDelete.Pass.replay
