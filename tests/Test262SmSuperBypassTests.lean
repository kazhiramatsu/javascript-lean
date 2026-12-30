import Test262SmSuperBypass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperBypass.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class toStringTest{constructor(){this.foo='demo'}test(){\nassert.sameValue(super.toString(),super['toString']());\nassert.sameValue(super.toString(),this.toString())}}\nnew toStringTest().test()\nlet toStrOL={test(){assert.sameValue(super.toString(),super[\"toString\"]());\nassert.sameValue(super.toString(),this.toString())}}\ntoStrOL.test()" = some true := by kernel_rfl
example : inspect "class base{constructor(){}}\nclass derived extends base{constructor(){super();this.prop='one'}\ntoString(){throw \"ignored\"}\ntestSkipGet(){assert.sameValue(super.prop,undefined)}\ntestSkipDerivedOverrides(){assert.sameValue(super['toString'](),Object.prototype.toString.call(this))}\ntestSkipSet(){super.prop='two';assert.sameValue(this.prop,'two');assert.sameValue(this.nonWritableProp,'locked');\nsuper.nonWritableProp='three';assert.sameValue(this.nonWritableProp,'three')}}\nObject.defineProperty(derived.prototype,'nonWritableProp',{writable:false,value:'locked'});\nlet instance=new derived();instance.testSkipGet();instance.testSkipDerivedOverrides();instance.testSkipSet()" = some true := by kernel_rfl
example : inspect "class base{constructor(){} static found(){this.foundCalled=false}\nstatic get accessor(){assert.sameValue(this,derived);return 17}\nnotFound(){}}\nclass derived extends base{constructor(){}static found(){throw 'blocked'}\nstatic get accessor(){throw 'also blocked'}\nstatic test(){assert.sameValue(super['notFound'],undefined);super.found();\nlet calledDesc=Object.getOwnPropertyDescriptor(derived,'foundCalled');\nassert.sameValue(calledDesc.value,false);assert.sameValue(super.accessor,17)}}\nderived.test()" = some true := by kernel_rfl
example : inspect "class toStringTest{constructor(){this.foo='demo'}test(){\nassert.sameValue(this.toString(),super['toString']());\nassert.sameValue(super.toString(),this.toString())}}\nnew toStringTest().test()\nlet toStrOL={test(){assert.sameValue(super.toString(),super[\"toString\"]());\nassert.sameValue(super.toString(),this.toString())}}\ntoStrOL.test()" = none := by kernel_rfl
example : inspect "class base{constructor(){}}\nclass derived extends base{constructor(){super();this.prop='one'}\ntoString(){throw \"ignored\"}\ntestSkipGet(){assert.sameValue(super.prop,undefined)}\ntestSkipDerivedOverrides(){assert.sameValue(super['toString'](),Object.prototype.toString.call(this))}\ntestSkipSet(){super.prop='two';assert.sameValue(this.prop,'two');assert.sameValue(this.nonWritableProp,'locked');\nsuper.nonWritableProp='three';assert.sameValue(this.nonWritableProp,'three')}}\nObject.defineProperty(derived.prototype,'nonWritableProp',{writable:false,value:'else'});\nlet instance=new derived();instance.testSkipGet();instance.testSkipDerivedOverrides();instance.testSkipSet()" = some false := by kernel_rfl
example : inspect "class base{constructor(){}}\nclass derived extends base{constructor(){super();this.prop='one'}\ntoString(){throw \"ignored\"}\ntestSkipGet(){assert.sameValue(super.prop,undefined)}\ntestSkipDerivedOverrides(){assert.sameValue(super['toString'](),Object.prototype.toString.call(this))}\ntestSkipSet(){super.prop='two';assert.sameValue(this.prop,'two');assert.sameValue(this.nonWritableProp,'locked');\nsuper.nonWritableProp='three';assert.sameValue(this.nonWritableProp,'three')}}\nObject.defineProperty(derived.prototype,'nonWritableProp',{writable:true,value:'locked'});\nlet instance=new derived();instance.testSkipGet();instance.testSkipDerivedOverrides();instance.testSkipSet()" = none := by kernel_rfl
example : inspect "class base{constructor(){}}\nclass derived extends base{constructor(){super();this.prop='one'}\ntoString(){throw \"ignored\"}\ntestSkipGet(){assert.sameValue(super.prop,undefined)}\ntestSkipDerivedOverrides(){assert.sameValue(super['toString'](),Object.prototype.toString.call(this))}\ntestSkipSet(){super.prop='two';assert.sameValue(this.prop,'two');assert.sameValue(this.nonWritableProp,'locked');\nthis.nonWritableProp='three';assert.sameValue(this.nonWritableProp,'three')}}\nObject.defineProperty(derived.prototype,'nonWritableProp',{writable:false,value:'locked'});\nlet instance=new derived();instance.testSkipGet();instance.testSkipDerivedOverrides();instance.testSkipSet()" = none := by kernel_rfl
example : inspect "class base{constructor(){} static found(){this.foundCalled=false}\nstatic get accessor(){assert.sameValue(this,derived);return 17}\nnotFound(){}}\nclass derived extends base{constructor(){}static found(){throw 'blocked'}\nstatic get accessor(){throw 'also blocked'}\nstatic test(){assert.sameValue(super['notFound'],undefined);super.found();\nlet calledDesc=Object.getOwnPropertyDescriptor(derived,'foundCalled');\nassert.sameValue(calledDesc.value,true);assert.sameValue(super.accessor,17)}}\nderived.test()" = some false := by kernel_rfl
example : inspect "class base{constructor(){} static found(){this.foundCalled=false}\nstatic get accessor(){assert.sameValue(this,derived);return 17}\nnotFound(){}}\nclass derived extends base{constructor(){}static found(){throw 'blocked'}\nstatic get accessor(){throw 'also blocked'}\nstatic test(){assert.sameValue(super['notFound'],undefined);super.found();\nlet calledDesc=Object.getOwnPropertyDescriptor(derived,'foundCalled');\nassert.sameValue(calledDesc.value,false);assert.sameValue(super.accessor,9)}}\nderived.test()" = some false := by kernel_rfl
example : inspect "class base{constructor(){} static found(){this.foundCalled=false}\nstatic get accessor(){assert.sameValue(this,derived);return\n17}\nnotFound(){}}\nclass derived extends base{constructor(){}static found(){throw 'blocked'}\nstatic get accessor(){throw 'also blocked'}\nstatic test(){assert.sameValue(super['notFound'],undefined);super.found();\nlet calledDesc=Object.getOwnPropertyDescriptor(derived,'foundCalled');\nassert.sameValue(calledDesc.value,false);assert.sameValue(super.accessor,17)}}\nderived.test()" = none := by kernel_rfl
example : inspect "class base{constructor(){} static found(){this.foundCalled=false}\nstatic get accessor(){assert.sameValue(this,derived);return 17}\nnotFound(){}}\nclass derived extends base{constructor(){}static found(){throw 'blocked'}\nstatic get accessor(){throw 'also blocked'}\nstatic test(){assert.sameValue(super['notFound'],undefined);this.found();\nlet calledDesc=Object.getOwnPropertyDescriptor(derived,'foundCalled');\nassert.sameValue(calledDesc.value,false);assert.sameValue(super.accessor,17)}}\nderived.test()" = none := by kernel_rfl

end JsProof.Test262.SmSuperBypass.Tests

#print axioms JsProof.Test262.SmSuperBypass.lex
#print axioms JsProof.Test262.SmSuperBypass.Changes
#print axioms JsProof.Test262.SmSuperBypass.StaticData
#print axioms JsProof.Test262.SmSuperBypass.Program
#print axioms JsProof.Test262.SmSuperBypass.finishLine
#print axioms JsProof.Test262.SmSuperBypass.throws
#print axioms JsProof.Test262.SmSuperBypass.assertions
#print axioms JsProof.Test262.SmSuperBypass.basic
#print axioms JsProof.Test262.SmSuperBypass.checkThis
#print axioms JsProof.Test262.SmSuperBypass.write
#print axioms JsProof.Test262.SmSuperBypass.run
#print axioms JsProof.Test262.SmSuperBypass.header
#print axioms JsProof.Test262.SmSuperBypass.skips
#print axioms JsProof.Test262.SmSuperBypass.funHead
#print axioms JsProof.Test262.SmSuperBypass.getter
#print axioms JsProof.Test262.SmSuperBypass.statics
#print axioms JsProof.Test262.SmSuperBypass.parse
#print axioms JsProof.Test262.SmSuperBypass.text
#print axioms JsProof.Test262.SmSuperBypass.caller
#print axioms JsProof.Test262.SmSuperBypass.start
#print axioms JsProof.Test262.SmSuperBypass.tagging
#print axioms JsProof.Test262.SmSuperBypass.tag
#print axioms JsProof.Test262.SmSuperBypass.applyTag
#print axioms JsProof.Test262.SmSuperBypass.viaSuper
#print axioms JsProof.Test262.SmSuperBypass.viaThis
#print axioms JsProof.Test262.SmSuperBypass.Tagged
#print axioms JsProof.Test262.SmSuperBypass.Plain.proto
#print axioms JsProof.Test262.SmSuperBypass.Plain.home
#print axioms JsProof.Test262.SmSuperBypass.Plain.init
#print axioms JsProof.Test262.SmSuperBypass.Plain.ready
#print axioms JsProof.Test262.SmSuperBypass.Plain.made
#print axioms JsProof.Test262.SmSuperBypass.Plain.foo
#print axioms JsProof.Test262.SmSuperBypass.Plain.updated
#print axioms JsProof.Test262.SmSuperBypass.Plain.body
#print axioms JsProof.Test262.SmSuperBypass.Plain.literal
#print axioms JsProof.Test262.SmSuperBypass.Plain.Both
#print axioms JsProof.Test262.SmSuperBypass.Plain.both
#print axioms JsProof.Test262.SmSuperBypass.Skip.base
#print axioms JsProof.Test262.SmSuperBypass.Skip.h0
#print axioms JsProof.Test262.SmSuperBypass.Skip.h1
#print axioms JsProof.Test262.SmSuperBypass.Skip.h2
#print axioms JsProof.Test262.SmSuperBypass.Skip.h3
#print axioms JsProof.Test262.SmSuperBypass.Skip.h4
#print axioms JsProof.Test262.SmSuperBypass.Skip.layout
#print axioms JsProof.Test262.SmSuperBypass.Skip.f1
#print axioms JsProof.Test262.SmSuperBypass.Skip.f2
#print axioms JsProof.Test262.SmSuperBypass.Skip.f3
#print axioms JsProof.Test262.SmSuperBypass.Skip.f4
#print axioms JsProof.Test262.SmSuperBypass.Skip.fields
#print axioms JsProof.Test262.SmSuperBypass.Skip.k
#print axioms JsProof.Test262.SmSuperBypass.Skip.locked
#print axioms JsProof.Test262.SmSuperBypass.Skip.ready
#print axioms JsProof.Test262.SmSuperBypass.Skip.built
#print axioms JsProof.Test262.SmSuperBypass.Skip.recv
#print axioms JsProof.Test262.SmSuperBypass.Skip.prop
#print axioms JsProof.Test262.SmSuperBypass.Skip.first
#print axioms JsProof.Test262.SmSuperBypass.Skip.second
#print axioms JsProof.Test262.SmSuperBypass.Skip.third
#print axioms JsProof.Test262.SmSuperBypass.Skip.regular
#print axioms JsProof.Test262.SmSuperBypass.Skip.byCall
#print axioms JsProof.Test262.SmSuperBypass.Skip.op
#print axioms JsProof.Test262.SmSuperBypass.Skip.Shape
#print axioms JsProof.Test262.SmSuperBypass.Skip.shape
#print axioms JsProof.Test262.SmSuperBypass.Skip.Writes
#print axioms JsProof.Test262.SmSuperBypass.Skip.writes
#print axioms JsProof.Test262.SmSuperBypass.Static.accessor
#print axioms JsProof.Test262.SmSuperBypass.Static.prop
#print axioms JsProof.Test262.SmSuperBypass.Static.getter
#print axioms JsProof.Test262.SmSuperBypass.Static.root
#print axioms JsProof.Test262.SmSuperBypass.Static.c0
#print axioms JsProof.Test262.SmSuperBypass.Static.c1
#print axioms JsProof.Test262.SmSuperBypass.Static.c2
#print axioms JsProof.Test262.SmSuperBypass.Static.f1
#print axioms JsProof.Test262.SmSuperBypass.Static.initial
#print axioms JsProof.Test262.SmSuperBypass.Static.method
#print axioms JsProof.Test262.SmSuperBypass.Static.get
#print axioms JsProof.Test262.SmSuperBypass.Static.base
#print axioms JsProof.Test262.SmSuperBypass.Static.home
#print axioms JsProof.Test262.SmSuperBypass.Static.h0
#print axioms JsProof.Test262.SmSuperBypass.Static.h1
#print axioms JsProof.Test262.SmSuperBypass.Static.h2
#print axioms JsProof.Test262.SmSuperBypass.Static.h3
#print axioms JsProof.Test262.SmSuperBypass.Static.layout
#print axioms JsProof.Test262.SmSuperBypass.Static.fn1
#print axioms JsProof.Test262.SmSuperBypass.Static.fn2
#print axioms JsProof.Test262.SmSuperBypass.Static.ready
#print axioms JsProof.Test262.SmSuperBypass.Static.Built
#print axioms JsProof.Test262.SmSuperBypass.Static.built
#print axioms JsProof.Test262.SmSuperBypass.Static.target
#print axioms JsProof.Test262.SmSuperBypass.Static.mark
#print axioms JsProof.Test262.SmSuperBypass.Static.stored
#print axioms JsProof.Test262.SmSuperBypass.Static.descriptor
#print axioms JsProof.Test262.SmSuperBypass.Static.recv
#print axioms JsProof.Test262.SmSuperBypass.Static.calls
#print axioms JsProof.Test262.SmSuperBypass.Static.ops
#print axioms JsProof.Test262.SmSuperBypass.Static.invoke
#print axioms JsProof.Test262.SmSuperBypass.Static.Trace
#print axioms JsProof.Test262.SmSuperBypass.Static.trace
#print axioms JsProof.Test262.SmSuperBypass.approved
#print axioms JsProof.Test262.SmSuperBypass.Runs
#print axioms JsProof.Test262.SmSuperBypass.asserted
#print axioms JsProof.Test262.SmSuperBypass.approved_iff
#print axioms JsProof.Test262.SmSuperBypass.Pass
#print axioms JsProof.Test262.SmSuperBypass.verified
#print axioms JsProof.Test262.SmSuperBypass.Pass.replay
