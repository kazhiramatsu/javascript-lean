import Test262SmSuperPattern
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperPattern.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class Root {constructor(){}}\nlet seenValues;\nObject.defineProperty(Root.prototype,\"minutes\",{set(x){assert.sameValue(x,17);seenValues.push(x);}});\nObject.defineProperty(Root.prototype,\"intendent\",{set(x){assert.sameValue(x,\"new\");seenValues.push(x)}});\nconst testArr=[17,\"new\"];\nclass Mid extends Root{\n constructor(){super()}\n prepForTest(){seenValues=[]}\n testAsserts(){assert.compareArray(seenValues,testArr)}\n testProps(){this.prepForTest();[super.minutes,super.intendent]=testArr;this.testAsserts()}\n testElems(){this.prepForTest();[super[\"minutes\"],super[\"intendent\"]]=testArr;this.testAsserts()}\n}\nlet d=new Mid();d.testProps();d.testElems()" = some true := by kernel_rfl
example : inspect "class Root {constructor(){}}\nlet seenValues;\nObject.defineProperty(Root.prototype,\"minutes\",{set(x){assert.sameValue(x,17);seenValues.push(x);}});\nObject.defineProperty(Root.prototype,\"intendent\",{set(x){assert.sameValue(x,\"new\");seenValues.push(x)}});\nconst testArr=[7,\"new\"];\nclass Mid extends Root{\n constructor(){super()}\n prepForTest(){seenValues=[]}\n testAsserts(){assert.compareArray(seenValues,testArr)}\n testProps(){this.prepForTest();[super.minutes,super.intendent]=testArr;this.testAsserts()}\n testElems(){this.prepForTest();[super[\"minutes\"],super[\"intendent\"]]=testArr;this.testAsserts()}\n}\nlet d=new Mid();d.testProps();d.testElems()" = some false := by kernel_rfl
example : inspect "class Root {constructor(){}}\nlet seenValues;\nObject.defineProperty(Root.prototype,\"minutes\",{set(x){assert.sameValue(x,17);seenValues.push(x);}});\nObject.defineProperty(Root.prototype,\"intendent\",{set(x){assert.sameValue(x,\"not new\");seenValues.push(x)}});\nconst testArr=[17,\"new\"];\nclass Mid extends Root{\n constructor(){super()}\n prepForTest(){seenValues=[]}\n testAsserts(){assert.compareArray(seenValues,testArr)}\n testProps(){this.prepForTest();[super.minutes,super.intendent]=testArr;this.testAsserts()}\n testElems(){this.prepForTest();[super[\"minutes\"],super[\"intendent\"]]=testArr;this.testAsserts()}\n}\nlet d=new Mid();d.testProps();d.testElems()" = some false := by kernel_rfl
example : inspect "class Root {constructor(){}}\nlet seenValues;\nObject.defineProperty(Root.prototype,\"minutes\",{set(x){assert.sameValue(x,17);seenValues.push(x);}});\nObject.defineProperty(Root.prototype,\"intendent\",{set(x){assert.sameValue(x,\"new\");seenValues.push(x)}});\nconst testArr=[17,\"new\"];\nclass Mid extends Root{\n constructor(){super()}\n prepForTest(){seenValues=[]}\n testAsserts(){assert.compareArray(seenValues,testArr)}\n testProps(){this.prepForTest();[super.intendent,super.minutes]=testArr;this.testAsserts()}\n testElems(){this.prepForTest();[super[\"minutes\"],super[\"intendent\"]]=testArr;this.testAsserts()}\n}\nlet d=new Mid();d.testProps();d.testElems()" = none := by kernel_rfl
example : inspect "class Root {constructor(){}}\nlet seenValues;\nObject.defineProperty(Root.prototype,\"minutes\",{set(x){assert.sameValue(x,17);seenValues.push(x);}});\nObject.defineProperty(Root.prototype,\"intendent\",{set(x){assert.sameValue(x,\"new\");seenValues.push(x)}});\nconst testArr=[17,\"new\"];\nclass Mid extends Root{\n constructor(){super()}\n prepForTest(){seenValues=[]}\n testAsserts(){assert.compareArray(seenValues,testArr)}\n testProps(){this.prepForTest();[super.minutes,super.intendent]=testArr;this.testAsserts()}\n testElems(){this.prepForTest();[super.minutes,super[\"intendent\"]]=testArr;this.testAsserts()}\n}\nlet d=new Mid();d.testProps();d.testElems()" = none := by kernel_rfl
example : inspect "class Root {constructor(){}}\nlet seenValues;\nObject.defineProperty(Root.prototype,\"minutes\",{set(x){assert.sameValue(x,17);seenValues.push(x);}});\nObject.defineProperty(Root.prototype,\"intendent\",{set(x){assert.sameValue(x,\"new\");seenValues.push(x)}});\nconst testArr=[17,\"new\"];\nclass Mid extends Root{\n constructor(){super()}\n prepForTest(){seenValues=[]}\n testAsserts(){assert.compareArray(seenValues,testArr)}\n testProps(){this.prepForTest();[super.minutes,super.intendent]=testArr;this.testAsserts()}\n testElems(){this.prepForTest();[super[\"minutes\"],super[\"intendent\"]]=testArr;this.testAsserts()}\n}\nlet d=new Mid();d.testProps()" = none := by kernel_rfl
example : inspect "class Root {constructor(){}}\nlet seenValues;\nObject.defineProperty(Root.prototype,\"minutes\",{set(x){assert.sameValue(x,17);seenValues.push(x);}});\nObject.defineProperty(Root.prototype,\"intendent\",{set(x){assert.sameValue(x,\"new\");seenValues.push(x)}});\nconst testArr=[17,\"new\"];\nclass seenValues extends Root{\n constructor(){super()}\n prepForTest(){seenValues=[]}\n testAsserts(){assert.compareArray(seenValues,testArr)}\n testProps(){this.prepForTest();[super.minutes,super.intendent]=testArr;this.testAsserts()}\n testElems(){this.prepForTest();[super[\"minutes\"],super[\"intendent\"]]=testArr;this.testAsserts()}\n}\nlet d=new seenValues();d.testProps();d.testElems()" = none := by kernel_rfl

end JsProof.Test262.SmSuperPattern.Tests

#print axioms JsProof.Test262.SmSuperPattern.lex
#print axioms JsProof.Test262.SmSuperPattern.Program
#print axioms JsProof.Test262.SmSuperPattern.validName
#print axioms JsProof.Test262.SmSuperPattern.openSetter
#print axioms JsProof.Test262.SmSuperPattern.closeSetter
#print axioms JsProof.Test262.SmSuperPattern.member
#print axioms JsProof.Test262.SmSuperPattern.block
#print axioms JsProof.Test262.SmSuperPattern.invoke
#print axioms JsProof.Test262.SmSuperPattern.parse
#print axioms JsProof.Test262.SmSuperPattern.proto0
#print axioms JsProof.Test262.SmSuperPattern.fields
#print axioms JsProof.Test262.SmSuperPattern.proto1
#print axioms JsProof.Test262.SmSuperPattern.proto2
#print axioms JsProof.Test262.SmSuperPattern.setFn
#print axioms JsProof.Test262.SmSuperPattern.base
#print axioms JsProof.Test262.SmSuperPattern.init
#print axioms JsProof.Test262.SmSuperPattern.installedBase
#print axioms JsProof.Test262.SmSuperPattern.v
#print axioms JsProof.Test262.SmSuperPattern.w
#print axioms JsProof.Test262.SmSuperPattern.source
#print axioms JsProof.Test262.SmSuperPattern.given
#print axioms JsProof.Test262.SmSuperPattern.home
#print axioms JsProof.Test262.SmSuperPattern.h1
#print axioms JsProof.Test262.SmSuperPattern.h2
#print axioms JsProof.Test262.SmSuperPattern.h3
#print axioms JsProof.Test262.SmSuperPattern.h4
#print axioms JsProof.Test262.SmSuperPattern.f1
#print axioms JsProof.Test262.SmSuperPattern.f2
#print axioms JsProof.Test262.SmSuperPattern.f3
#print axioms JsProof.Test262.SmSuperPattern.f4
#print axioms JsProof.Test262.SmSuperPattern.layout
#print axioms JsProof.Test262.SmSuperPattern.declared
#print axioms JsProof.Test262.SmSuperPattern.first
#print axioms JsProof.Test262.SmSuperPattern.second
#print axioms JsProof.Test262.SmSuperPattern.third
#print axioms JsProof.Test262.SmSuperPattern.ready
#print axioms JsProof.Test262.SmSuperPattern.runStart
#print axioms JsProof.Test262.SmSuperPattern.plan
#print axioms JsProof.Test262.SmSuperPattern.Realm
#print axioms JsProof.Test262.SmSuperPattern.built
#print axioms JsProof.Test262.SmSuperPattern.empty
#print axioms JsProof.Test262.SmSuperPattern.append
#print axioms JsProof.Test262.SmSuperPattern.one
#print axioms JsProof.Test262.SmSuperPattern.two
#print axioms JsProof.Test262.SmSuperPattern.push
#print axioms JsProof.Test262.SmSuperPattern.Pushed
#print axioms JsProof.Test262.SmSuperPattern.Pushed.run
#print axioms JsProof.Test262.SmSuperPattern.Live
#print axioms JsProof.Test262.SmSuperPattern.pushFirst
#print axioms JsProof.Test262.SmSuperPattern.pushSecond
#print axioms JsProof.Test262.SmSuperPattern.pending
#print axioms JsProof.Test262.SmSuperPattern.expected
#print axioms JsProof.Test262.SmSuperPattern.checkAndPush
#print axioms JsProof.Test262.SmSuperPattern.calls
#print axioms JsProof.Test262.SmSuperPattern.ops
#print axioms JsProof.Test262.SmSuperPattern.Setter
#print axioms JsProof.Test262.SmSuperPattern.setter
#print axioms JsProof.Test262.SmSuperPattern.Matched
#print axioms JsProof.Test262.SmSuperPattern.checks
#print axioms JsProof.Test262.SmSuperPattern.checks_iff
#print axioms JsProof.Test262.SmSuperPattern.result
#print axioms JsProof.Test262.SmSuperPattern.added
#print axioms JsProof.Test262.SmSuperPattern.Item
#print axioms JsProof.Test262.SmSuperPattern.Stable
#print axioms JsProof.Test262.SmSuperPattern.Stable.add
#print axioms JsProof.Test262.SmSuperPattern.Stable.outside
#print axioms JsProof.Test262.SmSuperPattern.readData
#print axioms JsProof.Test262.SmSuperPattern.Stable.pull
#print axioms JsProof.Test262.SmSuperPattern.Stable.target
#print axioms JsProof.Test262.SmSuperPattern.process
#print axioms JsProof.Test262.SmSuperPattern.initLog
#print axioms JsProof.Test262.SmSuperPattern.acquired
#print axioms JsProof.Test262.SmSuperPattern.interim
#print axioms JsProof.Test262.SmSuperPattern.final
#print axioms JsProof.Test262.SmSuperPattern.done
#print axioms JsProof.Test262.SmSuperPattern.closeHooks
#print axioms JsProof.Test262.SmSuperPattern.Round
#print axioms JsProof.Test262.SmSuperPattern.compared
#print axioms JsProof.Test262.SmSuperPattern.Stable.finds
#print axioms JsProof.Test262.SmSuperPattern.closeMethod
#print axioms JsProof.Test262.SmSuperPattern.round
#print axioms JsProof.Test262.SmSuperPattern.approved
#print axioms JsProof.Test262.SmSuperPattern.retained
#print axioms JsProof.Test262.SmSuperPattern.Runs
#print axioms JsProof.Test262.SmSuperPattern.approved_iff
#print axioms JsProof.Test262.SmSuperPattern.Pass
#print axioms JsProof.Test262.SmSuperPattern.verified
#print axioms JsProof.Test262.SmSuperPattern.Pass.replay
