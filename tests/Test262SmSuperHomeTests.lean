import Test262SmSuperHome
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperHome.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class base { constructor(){} test(expectedThis){ assert.sameValue(this,expectedThis); } }\nclass derived extends base {\n constructor(){super()} test(expected){super.test(expected)}\n testArrow(){return (()=>super.test(this))}\n [\"testCPN\"](expected){super.test(expected)}\n}\nlet derivedInstance=new derived();\nderivedInstance.test(derivedInstance);\nderivedInstance.testCPN(derivedInstance);\nlet obj={test:derivedInstance.test}; obj.test(obj);\nlet testSolo=derivedInstance.test; testSolo(undefined);\nlet anotherObject={};\nderivedInstance.test.call(anotherObject,anotherObject);\nlet strThis=\"sample\";\nderivedInstance.test.call(strThis,strThis);\nlet arrowTest=derivedInstance.testArrow();arrowTest();\nclass base1{constructor(){}test(){return \"red\"}}\nclass base2{constructor(){}test(){return \"blue\"}}\nlet animals=[];\nfor(let exprBase of [base1,base2])\n  new class extends exprBase {constructor(){super()}test(){animals.push(super[\"test\"]())}}().test();\nassert.compareArray(animals,[\"red\",\"blue\"])" = some true := by kernel_rfl
example : inspect "class base { constructor(){} test(expectedThis){ assert.sameValue(this,expectedThis); } }\nclass derived extends base {\n constructor(){super()} test(expected){super.test(expected)}\n testArrow(){return (()=>super.test(this))}\n [\"testCPN\"](expected){super.test(expected)}\n}\nlet derivedInstance=new derived();\nderivedInstance.test(derivedInstance);\nderivedInstance.testCPN(derivedInstance);\nlet obj={test:derivedInstance.test}; obj.test(obj);\nlet testSolo=derivedInstance.test; testSolo(undefined);\nlet anotherObject={};\nderivedInstance.test.call(anotherObject,anotherObject);\nlet strThis=\"sample\";\nderivedInstance.test.call(strThis,strThis);\nlet arrowTest=derivedInstance.testArrow();arrowTest();\nclass base1{constructor(){}test(){return \"red\"}}\nclass base2{constructor(){}test(){return \"blue\"}}\nlet animals=[];\nfor(let exprBase of [base1,base2])\n  new class extends exprBase {constructor(){super()}test(){animals.push(super[\"test\"]())}}().test();\nassert.compareArray(animals,[\"blue\",\"red\"])" = some false := by kernel_rfl
example : inspect "class base { constructor(){} test(expectedThis){ assert.sameValue(this,expectedThis); } }\nclass derived extends base {\n constructor(){super()} test(expected){super.test(expected)}\n testArrow(){return (()=>super.test(this))}\n [\"testCPN\"](expected){super.test(expected)}\n}\nlet derivedInstance=new derived();\nderivedInstance.test(derivedInstance);\nderivedInstance.testCPN(derivedInstance);\nlet obj={test:derivedInstance.test}; obj.test(derivedInstance);\nlet testSolo=derivedInstance.test; testSolo(undefined);\nlet anotherObject={};\nderivedInstance.test.call(anotherObject,anotherObject);\nlet strThis=\"sample\";\nderivedInstance.test.call(strThis,strThis);\nlet arrowTest=derivedInstance.testArrow();arrowTest();\nclass base1{constructor(){}test(){return \"red\"}}\nclass base2{constructor(){}test(){return \"blue\"}}\nlet animals=[];\nfor(let exprBase of [base1,base2])\n  new class extends exprBase {constructor(){super()}test(){animals.push(super[\"test\"]())}}().test();\nassert.compareArray(animals,[\"red\",\"blue\"])" = none := by kernel_rfl
example : inspect "class base { constructor(){} test(expectedThis){ assert.sameValue(this,expectedThis); } }\nclass derived extends base {\n constructor(){super()} test(expected){super.test(expected)}\n testArrow(){return\n(()=>super.test(this))}\n [\"testCPN\"](expected){super.test(expected)}\n}\nlet derivedInstance=new derived();\nderivedInstance.test(derivedInstance);\nderivedInstance.testCPN(derivedInstance);\nlet obj={test:derivedInstance.test}; obj.test(obj);\nlet testSolo=derivedInstance.test; testSolo(undefined);\nlet anotherObject={};\nderivedInstance.test.call(anotherObject,anotherObject);\nlet strThis=\"sample\";\nderivedInstance.test.call(strThis,strThis);\nlet arrowTest=derivedInstance.testArrow();arrowTest();\nclass base1{constructor(){}test(){return \"red\"}}\nclass base2{constructor(){}test(){return \"blue\"}}\nlet animals=[];\nfor(let exprBase of [base1,base2])\n  new class extends exprBase {constructor(){super()}test(){animals.push(super[\"test\"]())}}().test();\nassert.compareArray(animals,[\"red\",\"blue\"])" = none := by kernel_rfl
example : inspect "class base { constructor(){} test(expectedThis){ assert.sameValue(this,expectedThis); } }\nclass derived extends base {\n constructor(){super()} test(expected){super.test(expected)}\n testArrow(){return (()=>super.test(this))}\n [\"testCPN\"](expected){super.test(expected)}\n}\nlet derivedInstance=new derived();\nderivedInstance.test(derivedInstance);\nderivedInstance.testCPN(derivedInstance);\nlet obj={test:derivedInstance.test}; obj.test(obj);\nlet testSolo=derivedInstance.test; testSolo(undefined);\nlet anotherObject={};\nderivedInstance.test.call(anotherObject,anotherObject);\nlet strThis=\"sample\";\nderivedInstance.test.call(strThis,obj);\nlet arrowTest=derivedInstance.testArrow();arrowTest();\nclass base1{constructor(){}test(){return \"red\"}}\nclass base2{constructor(){}test(){return \"blue\"}}\nlet animals=[];\nfor(let exprBase of [base1,base2])\n  new class extends exprBase {constructor(){super()}test(){animals.push(super[\"test\"]())}}().test();\nassert.compareArray(animals,[\"red\",\"blue\"])" = none := by kernel_rfl
example : inspect "class base { constructor(){} test(expectedThis){ assert.sameValue(this,expectedThis); } }\nclass derived extends base {\n constructor(){super()} test(expected){super.test(expected)}\n testArrow(){return (()=>super.test(this))}\n [\"testCPN\"](expected){super.test(expected)}\n}\nlet derivedInstance=new derived();\nderivedInstance.test(derivedInstance);\nderivedInstance.testCPN(derivedInstance);\nlet obj={test:derivedInstance.test}; obj.test(obj);\nlet testSolo=derivedInstance.test; testSolo(undefined);\nlet anotherObject={};\nderivedInstance.test.call(anotherObject,anotherObject);\nlet strThis=\"sample\";\nderivedInstance.test.call(strThis,strThis);\nlet arrowTest=derivedInstance.testArrow();arrowTest();\nclass base1{constructor(){}test(){return \"red\"}}\nclass base2{constructor(){}test(){return \"blue\"}}\nlet animals=[];\nfor(let exprBase of [base1,base2])\n  new class extends base1 {constructor(){super()}test(){animals.push(super[\"test\"]())}}().test();\nassert.compareArray(animals,[\"red\",\"blue\"])" = none := by kernel_rfl

end JsProof.Test262.SmSuperHome.Tests

#print axioms JsProof.Test262.SmSuperHome.lex
#print axioms JsProof.Test262.SmSuperHome.Program
#print axioms JsProof.Test262.SmSuperHome.parent
#print axioms JsProof.Test262.SmSuperHome.child
#print axioms JsProof.Test262.SmSuperHome.baseMethod
#print axioms JsProof.Test262.SmSuperHome.inherited
#print axioms JsProof.Test262.SmSuperHome.derivedMethods
#print axioms JsProof.Test262.SmSuperHome.direct
#print axioms JsProof.Test262.SmSuperHome.letHead
#print axioms JsProof.Test262.SmSuperHome.viaCall
#print axioms JsProof.Test262.SmSuperHome.invocations
#print axioms JsProof.Test262.SmSuperHome.constantMethod
#print axioms JsProof.Test262.SmSuperHome.loop
#print axioms JsProof.Test262.SmSuperHome.parse
#print axioms JsProof.Test262.SmSuperHome.putMethod
#print axioms JsProof.Test262.SmSuperHome.addMethod
#print axioms JsProof.Test262.SmSuperHome.Creates
#print axioms JsProof.Test262.SmSuperHome.creates
#print axioms JsProof.Test262.SmSuperHome.plan
#print axioms JsProof.Test262.SmSuperHome.Constructed
#print axioms JsProof.Test262.SmSuperHome.construct
#print axioms JsProof.Test262.SmSuperHome.raw
#print axioms JsProof.Test262.SmSuperHome.location
#print axioms JsProof.Test262.SmSuperHome.Dispatch
#print axioms JsProof.Test262.SmSuperHome.dispatch
#print axioms JsProof.Test262.SmSuperHome.Dispatch.call
#print axioms JsProof.Test262.SmSuperHome.caller
#print axioms JsProof.Test262.SmSuperHome.start
#print axioms JsProof.Test262.SmSuperHome.firstClass
#print axioms JsProof.Test262.SmSuperHome.root0
#print axioms JsProof.Test262.SmSuperHome.root
#print axioms JsProof.Test262.SmSuperHome.layout
#print axioms JsProof.Test262.SmSuperHome.base
#print axioms JsProof.Test262.SmSuperHome.h0
#print axioms JsProof.Test262.SmSuperHome.h1
#print axioms JsProof.Test262.SmSuperHome.h2
#print axioms JsProof.Test262.SmSuperHome.h3
#print axioms JsProof.Test262.SmSuperHome.decl
#print axioms JsProof.Test262.SmSuperHome.method
#print axioms JsProof.Test262.SmSuperHome.arrowMethod
#print axioms JsProof.Test262.SmSuperHome.computed
#print axioms JsProof.Test262.SmSuperHome.named
#print axioms JsProof.Test262.SmSuperHome.arrows
#print axioms JsProof.Test262.SmSuperHome.complete
#print axioms JsProof.Test262.SmSuperHome.active
#print axioms JsProof.Test262.SmSuperHome.moved
#print axioms JsProof.Test262.SmSuperHome.copied
#print axioms JsProof.Test262.SmSuperHome.again
#print axioms JsProof.Test262.SmSuperHome.captured
#print axioms JsProof.Test262.SmSuperHome.owner
#print axioms JsProof.Test262.SmSuperHome.Built
#print axioms JsProof.Test262.SmSuperHome.built
#print axioms JsProof.Test262.SmSuperHome.compare
#print axioms JsProof.Test262.SmSuperHome.Applies
#print axioms JsProof.Test262.SmSuperHome.checks
#print axioms JsProof.Test262.SmSuperHome.Uses
#print axioms JsProof.Test262.SmSuperHome.uses
#print axioms JsProof.Test262.SmSuperHome.text
#print axioms JsProof.Test262.SmSuperHome.Bindings
#print axioms JsProof.Test262.SmSuperHome.bindings
#print axioms JsProof.Test262.SmSuperHome.Loop.literal
#print axioms JsProof.Test262.SmSuperHome.Loop.zero
#print axioms JsProof.Test262.SmSuperHome.Loop.rootMethod
#print axioms JsProof.Test262.SmSuperHome.Loop.firstClass
#print axioms JsProof.Test262.SmSuperHome.Loop.first
#print axioms JsProof.Test262.SmSuperHome.Loop.secondClass
#print axioms JsProof.Test262.SmSuperHome.Loop.second
#print axioms JsProof.Test262.SmSuperHome.Loop.allocated
#print axioms JsProof.Test262.SmSuperHome.Loop.parentArray
#print axioms JsProof.Test262.SmSuperHome.Loop.before
#print axioms JsProof.Test262.SmSuperHome.Loop.cursor
#print axioms JsProof.Test262.SmSuperHome.Loop.emitted
#print axioms JsProof.Test262.SmSuperHome.Loop.next
#print axioms JsProof.Test262.SmSuperHome.Loop.endOf
#print axioms JsProof.Test262.SmSuperHome.Loop.sub
#print axioms JsProof.Test262.SmSuperHome.Loop.shape
#print axioms JsProof.Test262.SmSuperHome.Loop.prepared
#print axioms JsProof.Test262.SmSuperHome.Loop.activated
#print axioms JsProof.Test262.SmSuperHome.Loop.x
#print axioms JsProof.Test262.SmSuperHome.Loop.y
#print axioms JsProof.Test262.SmSuperHome.Loop.called
#print axioms JsProof.Test262.SmSuperHome.Loop.interim
#print axioms JsProof.Test262.SmSuperHome.Loop.again
#print axioms JsProof.Test262.SmSuperHome.Loop.done
#print axioms JsProof.Test262.SmSuperHome.Loop.invoke
#print axioms JsProof.Test262.SmSuperHome.Loop.Body
#print axioms JsProof.Test262.SmSuperHome.Loop.earlier
#print axioms JsProof.Test262.SmSuperHome.Loop.later
#print axioms JsProof.Test262.SmSuperHome.Loop.FindsIndex
#print axioms JsProof.Test262.SmSuperHome.Loop.Pulled
#print axioms JsProof.Test262.SmSuperHome.Loop.pulled
#print axioms JsProof.Test262.SmSuperHome.Loop.exited
#print axioms JsProof.Test262.SmSuperHome.Loop.want1
#print axioms JsProof.Test262.SmSuperHome.Loop.want2
#print axioms JsProof.Test262.SmSuperHome.Loop.result
#print axioms JsProof.Test262.SmSuperHome.Loop.Trace
#print axioms JsProof.Test262.SmSuperHome.Loop.measure
#print axioms JsProof.Test262.SmSuperHome.Loop.emit
#print axioms JsProof.Test262.SmSuperHome.Loop.trace
#print axioms JsProof.Test262.SmSuperHome.heap
#print axioms JsProof.Test262.SmSuperHome.actual
#print axioms JsProof.Test262.SmSuperHome.wanted
#print axioms JsProof.Test262.SmSuperHome.match_iff
#print axioms JsProof.Test262.SmSuperHome.approved
#print axioms JsProof.Test262.SmSuperHome.Runs
#print axioms JsProof.Test262.SmSuperHome.approved_iff
#print axioms JsProof.Test262.SmSuperHome.Pass
#print axioms JsProof.Test262.SmSuperHome.verified
#print axioms JsProof.Test262.SmSuperHome.Pass.replay
