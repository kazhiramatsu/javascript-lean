import Test262SmSuperSequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperSequence.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class base {constructor(){} method(){this.methodCalled++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method(()=>delete base.prototype.method)}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw 'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+=(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,true);assert.sameValue(this.horse,\"red blue\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(TypeError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,27);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = some true := by kernel_rfl
example : inspect "class base {constructor(){} method(){this.methodCalled++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method(()=>delete base.prototype.method)}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw 'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+=(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,true);assert.sameValue(this.horse,\"red\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(TypeError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,27);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = some false := by kernel_rfl
example : inspect "class base {constructor(){} method(){this.methodCalled++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method(()=>delete base.prototype.method)}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw 'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+=(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,false);assert.sameValue(this.horse,\"red blue\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(TypeError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,27);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = some false := by kernel_rfl
example : inspect "class base {constructor(){} method(){this.methodCalled++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method(()=>delete base.prototype.method)}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw 'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+=(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,true);assert.sameValue(this.horse,\"red blue\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(TypeError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,28);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = some false := by kernel_rfl
example : inspect "class base {constructor(){} method(){this.methodCalled++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method((()=>delete base.prototype.method)())}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw 'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+=(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,true);assert.sameValue(this.horse,\"red blue\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(TypeError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,27);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = none := by kernel_rfl
example : inspect "class base {constructor(){} method(){this.methodCalled++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method(()=>delete base.prototype.method)}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw 'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+ =(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,true);assert.sameValue(this.horse,\"red blue\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(TypeError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,27);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = none := by kernel_rfl
example : inspect "class base {constructor(){} method(){this.methodCalled\n++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method(()=>delete base.prototype.method)}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw 'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+=(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,true);assert.sameValue(this.horse,\"red blue\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(TypeError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,27);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = none := by kernel_rfl
example : inspect "class base {constructor(){} method(){this.methodCalled++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method(()=>delete base.prototype.method)}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw\n'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+=(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,true);assert.sameValue(this.horse,\"red blue\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(TypeError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,27);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = none := by kernel_rfl
example : inspect "class base {constructor(){} method(){this.methodCalled++}}\nclass derived extends base {\n constructor(){super();this.methodCalled=0}\n testElem(){super[ruin()]}\n testProp(){super.method(ruin())}\n testPropCallDeleted(){super.method(()=>delete base.prototype.method)}\n testElemAssign(){super[\"prop\"]=ruin()}\n testAssignElemPropValChange(){\n let x=\"prop1\";super[x]=(()=>(x=\"prop2\",0))();\n assert.sameValue(this.prop1,0);assert.sameValue(this.prop2,undefined)}\n testAssignProp(){\n Object.defineProperty(base.prototype,\"piggy\",{configurable:true,set(){throw 'unused'}});\n super.piggy=(()=>delete base.prototype.piggy)()}\n testCompoundAssignProp(){\n let getterCalled=false;\n Object.defineProperty(base.prototype,\"horse\",{configurable:true,\n get(){getterCalled=true;return \"red \"},set(){throw \"also unused\"}});\n super.horse+=(()=>(delete base.prototype.horse,\"blue\"))();\n assert.sameValue(getterCalled,true);assert.sameValue(this.horse,\"red blue\")}\n}\nfunction ruin(){ Object.setPrototypeOf(derived.prototype,null);return 27 }\nfunction reset(){ Object.setPrototypeOf(derived.prototype,base.prototype) }\nlet instance=new derived();\nassert.throws(ReferenceError,()=>instance.testElem());reset();\ninstance.testProp();assert.sameValue(instance.methodCalled,1);reset();\ninstance.testPropCallDeleted();assert.sameValue(instance.methodCalled,2);\ninstance.testElemAssign();assert.sameValue(instance.prop,27);reset();\ninstance.testAssignElemPropValChange();instance.testAssignProp();instance.testCompoundAssignProp()" = none := by kernel_rfl

end JsProof.Test262.SmSuperSequence.Tests

#print axioms JsProof.Test262.SmSuperSequence.plusEq
#print axioms JsProof.Test262.SmSuperSequence.piece
#print axioms JsProof.Test262.SmSuperSequence.scheme
#print axioms JsProof.Test262.SmSuperSequence.lex
#print axioms JsProof.Test262.SmSuperSequence.Program
#print axioms JsProof.Test262.SmSuperSequence.endLine
#print axioms JsProof.Test262.SmSuperSequence.nextMethod
#print axioms JsProof.Test262.SmSuperSequence.quoted
#print axioms JsProof.Test262.SmSuperSequence.receiverCheck
#print axioms JsProof.Test262.SmSuperSequence.defs
#print axioms JsProof.Test262.SmSuperSequence.assignment
#print axioms JsProof.Test262.SmSuperSequence.define
#print axioms JsProof.Test262.SmSuperSequence.poison
#print axioms JsProof.Test262.SmSuperSequence.deletes
#print axioms JsProof.Test262.SmSuperSequence.simple
#print axioms JsProof.Test262.SmSuperSequence.inner
#print axioms JsProof.Test262.SmSuperSequence.functionHead
#print axioms JsProof.Test262.SmSuperSequence.actions
#print axioms JsProof.Test262.SmSuperSequence.invoke
#print axioms JsProof.Test262.SmSuperSequence.reset
#print axioms JsProof.Test262.SmSuperSequence.count
#print axioms JsProof.Test262.SmSuperSequence.parse
#print axioms JsProof.Test262.SmSuperSequence.initial
#print axioms JsProof.Test262.SmSuperSequence.proto
#print axioms JsProof.Test262.SmSuperSequence.root
#print axioms JsProof.Test262.SmSuperSequence.base
#print axioms JsProof.Test262.SmSuperSequence.layout
#print axioms JsProof.Test262.SmSuperSequence.h0
#print axioms JsProof.Test262.SmSuperSequence.d0
#print axioms JsProof.Test262.SmSuperSequence.f0
#print axioms JsProof.Test262.SmSuperSequence.h1
#print axioms JsProof.Test262.SmSuperSequence.d1
#print axioms JsProof.Test262.SmSuperSequence.f1
#print axioms JsProof.Test262.SmSuperSequence.h2
#print axioms JsProof.Test262.SmSuperSequence.d2
#print axioms JsProof.Test262.SmSuperSequence.f2
#print axioms JsProof.Test262.SmSuperSequence.h3
#print axioms JsProof.Test262.SmSuperSequence.d3
#print axioms JsProof.Test262.SmSuperSequence.f3
#print axioms JsProof.Test262.SmSuperSequence.h4
#print axioms JsProof.Test262.SmSuperSequence.d4
#print axioms JsProof.Test262.SmSuperSequence.f4
#print axioms JsProof.Test262.SmSuperSequence.h5
#print axioms JsProof.Test262.SmSuperSequence.d5
#print axioms JsProof.Test262.SmSuperSequence.f5
#print axioms JsProof.Test262.SmSuperSequence.h6
#print axioms JsProof.Test262.SmSuperSequence.d6
#print axioms JsProof.Test262.SmSuperSequence.f6
#print axioms JsProof.Test262.SmSuperSequence.h7
#print axioms JsProof.Test262.SmSuperSequence.d7
#print axioms JsProof.Test262.SmSuperSequence.ready
#print axioms JsProof.Test262.SmSuperSequence.home
#print axioms JsProof.Test262.SmSuperSequence.nullHome
#print axioms JsProof.Test262.SmSuperSequence.start
#print axioms JsProof.Test262.SmSuperSequence.countKey
#print axioms JsProof.Test262.SmSuperSequence.counted
#print axioms JsProof.Test262.SmSuperSequence.seeded
#print axioms JsProof.Test262.SmSuperSequence.recv
#print axioms JsProof.Test262.SmSuperSequence.self
#print axioms JsProof.Test262.SmSuperSequence.got
#print axioms JsProof.Test262.SmSuperSequence.called
#print axioms JsProof.Test262.SmSuperSequence.Setup
#print axioms JsProof.Test262.SmSuperSequence.setup
#print axioms JsProof.Test262.SmSuperSequence.ruin
#print axioms JsProof.Test262.SmSuperSequence.sever
#print axioms JsProof.Test262.SmSuperSequence.restore
#print axioms JsProof.Test262.SmSuperSequence.Reset
#print axioms JsProof.Test262.SmSuperSequence.Ruined
#print axioms JsProof.Test262.SmSuperSequence.missing
#print axioms JsProof.Test262.SmSuperSequence.recovered
#print axioms JsProof.Test262.SmSuperSequence.first
#print axioms JsProof.Test262.SmSuperSequence.Element
#print axioms JsProof.Test262.SmSuperSequence.element
#print axioms JsProof.Test262.SmSuperSequence.increment
#print axioms JsProof.Test262.SmSuperSequence.post
#print axioms JsProof.Test262.SmSuperSequence.execute
#print axioms JsProof.Test262.SmSuperSequence.applyMethod
#print axioms JsProof.Test262.SmSuperSequence.turn
#print axioms JsProof.Test262.SmSuperSequence.calledWith
#print axioms JsProof.Test262.SmSuperSequence.broken
#print axioms JsProof.Test262.SmSuperSequence.plusOne
#print axioms JsProof.Test262.SmSuperSequence.second
#print axioms JsProof.Test262.SmSuperSequence.FirstCall
#print axioms JsProof.Test262.SmSuperSequence.firstRun
#print axioms JsProof.Test262.SmSuperSequence.arrow
#print axioms JsProof.Test262.SmSuperSequence.passArrow
#print axioms JsProof.Test262.SmSuperSequence.passed
#print axioms JsProof.Test262.SmSuperSequence.plusTwo
#print axioms JsProof.Test262.SmSuperSequence.SecondCall
#print axioms JsProof.Test262.SmSuperSequence.secondRun
#print axioms JsProof.Test262.SmSuperSequence.prop
#print axioms JsProof.Test262.SmSuperSequence.lost
#print axioms JsProof.Test262.SmSuperSequence.stored
#print axioms JsProof.Test262.SmSuperSequence.third
#print axioms JsProof.Test262.SmSuperSequence.elementOp
#print axioms JsProof.Test262.SmSuperSequence.AssignmentStep
#print axioms JsProof.Test262.SmSuperSequence.assignmentStep
#print axioms JsProof.Test262.SmSuperSequence.slot
#print axioms JsProof.Test262.SmSuperSequence.cell
#print axioms JsProof.Test262.SmSuperSequence.localValue
#print axioms JsProof.Test262.SmSuperSequence.localWrite
#print axioms JsProof.Test262.SmSuperSequence.before
#print axioms JsProof.Test262.SmSuperSequence.reassigned
#print axioms JsProof.Test262.SmSuperSequence.changed
#print axioms JsProof.Test262.SmSuperSequence.fourth
#print axioms JsProof.Test262.SmSuperSequence.effect
#print axioms JsProof.Test262.SmSuperSequence.localOp
#print axioms JsProof.Test262.SmSuperSequence.SavedKey
#print axioms JsProof.Test262.SmSuperSequence.savedKey
#print axioms JsProof.Test262.SmSuperSequence.text
#print axioms JsProof.Test262.SmSuperSequence.calls
#print axioms JsProof.Test262.SmSuperSequence.ops
#print axioms JsProof.Test262.SmSuperSequence.remove
#print axioms JsProof.Test262.SmSuperSequence.setOnly
#print axioms JsProof.Test262.SmSuperSequence.installed
#print axioms JsProof.Test262.SmSuperSequence.allocated
#print axioms JsProof.Test262.SmSuperSequence.boobyTrap
#print axioms JsProof.Test262.SmSuperSequence.deleted
#print axioms JsProof.Test262.SmSuperSequence.withPig
#print axioms JsProof.Test262.SmSuperSequence.fifth
#print axioms JsProof.Test262.SmSuperSequence.simpleOp
#print axioms JsProof.Test262.SmSuperSequence.Plain
#print axioms JsProof.Test262.SmSuperSequence.plain
#print axioms JsProof.Test262.SmSuperSequence.access
#print axioms JsProof.Test262.SmSuperSequence.pair
#print axioms JsProof.Test262.SmSuperSequence.initialized
#print axioms JsProof.Test262.SmSuperSequence.prepared
#print axioms JsProof.Test262.SmSuperSequence.armed
#print axioms JsProof.Test262.SmSuperSequence.observed
#print axioms JsProof.Test262.SmSuperSequence.cleared
#print axioms JsProof.Test262.SmSuperSequence.join
#print axioms JsProof.Test262.SmSuperSequence.result
#print axioms JsProof.Test262.SmSuperSequence.final
#print axioms JsProof.Test262.SmSuperSequence.rhs
#print axioms JsProof.Test262.SmSuperSequence.calculate
#print axioms JsProof.Test262.SmSuperSequence.compoundOp
#print axioms JsProof.Test262.SmSuperSequence.Combined
#print axioms JsProof.Test262.SmSuperSequence.sequence
#print axioms JsProof.Test262.SmSuperSequence.combined
#print axioms JsProof.Test262.SmSuperSequence.approved
#print axioms JsProof.Test262.SmSuperSequence.Assertions
#print axioms JsProof.Test262.SmSuperSequence.Runs
#print axioms JsProof.Test262.SmSuperSequence.got_iff
#print axioms JsProof.Test262.SmSuperSequence.approved_iff
#print axioms JsProof.Test262.SmSuperSequence.Pass
#print axioms JsProof.Test262.SmSuperSequence.verified
#print axioms JsProof.Test262.SmSuperSequence.Pass.replay
