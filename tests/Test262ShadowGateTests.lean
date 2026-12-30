import Test262ShadowGate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowGate.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();let count=0;const specifier=Object.create(null);specifier.valueOf=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier.valueOf=function(){count+=1000;throw new Error(\"unreachable\");};specifier.toString=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier[Symbol.toPrimitive]=function(){count+=1;throw new Test262Error();};specifier.toString=function(){count+=1000;throw new Error(\"unreachable\");};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"feature\");assert.sameValue(isConstructor(ShadowRealm.prototype.evaluate),false,\"construct\");assert.throws(TypeError,()=>{new ShadowRealm.prototype.evaluate(\"\");});const r=new ShadowRealm();r.evaluate(\"globalThis.x = 0\");assert.throws(TypeError,()=>{new r.evaluate(\"globalThis.x += 1;\");},\"blocked\");assert.sameValue(r.evaluate(\"globalThis.x\"),0,\"still zero\");" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");assert.sameValue(isConstructor(ShadowRealm.prototype.importValue),false,\"construct\");assert.throws(TypeError,()=>{new ShadowRealm.prototype.importValue(\"a\",\"b\");},\"reject\");const r=new ShadowRealm();assert.throws(TypeError,()=>{new r.importValue(\"c\",\"d\");},\"deny\");" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"feature\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate([\"test\"]));assert.throws(TypeError,()=>r.evaluate({[Symbol.toPrimitive](){return \"X\";}}));assert.throws(TypeError,()=>r.evaluate(1));assert.throws(TypeError,()=>r.evaluate(null));assert.throws(TypeError,()=>r.evaluate(undefined));assert.throws(TypeError,()=>r.evaluate(true));assert.throws(TypeError,()=>r.evaluate(false));assert.throws(TypeError,()=>r.evaluate(new String(\"boxed\")));" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"feature\");const r=new ShadowRealm();const bogus={};assert.throws(TypeError,function(){r.evaluate.call(bogus,\"(\");},\"wrong brand\");" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();const bogus={};assert.throws(TypeError,function(){r.importValue.call(bogus,\"(\",\"export\");},\"wrong brand\");" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();let count=0;const exportName={toString(){count+=1;throw new Test262Error();}};assert.throws(TypeError,()=>{r.importValue(\"\",exportName);});assert.sameValue(count,0);" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();let count=0;const exportName={toString(){count+=1;throw new Test262Error();}};assert.throws(TypeError,()=>{r.importValue(\"\",exportName);});assert.sameValue(count,0);" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();let count=0;const specifier=Object.create(null);specifier.valueOf=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier.valueOf=function(){count+=1000;throw new Error(\"unreachable\");};specifier.toString=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier[Symbol.toPrimitive]=function(){count+=1;throw new Test262Error();};specifier.toString=function(){count+=1000;throw new Error(\"unreachable\");};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();let count=0;const specifier=Object.create(null);specifier.valueOf=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,0,\"done\");count=0;specifier.valueOf=function(){count+=1000;throw new Error(\"unreachable\");};specifier.toString=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier[Symbol.toPrimitive]=function(){count+=1;throw new Test262Error();};specifier.toString=function(){count+=1000;throw new Error(\"unreachable\");};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();let count=0;const specifier=Object.create(null);specifier.valueOf=function(){count+=1;throw\nnew Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier.valueOf=function(){count+=1000;throw new Error(\"unreachable\");};specifier.toString=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier[Symbol.toPrimitive]=function(){count+=1;throw new Test262Error();};specifier.toString=function(){count+=1000;throw new Error(\"unreachable\");};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();let count=0;const specifier=Object.create(null);specifier.valueOf=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier.valueOf=function(){count+=1;throw new Error(\"unreachable\");};specifier.toString=function(){count+=1;throw new Test262Error();};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");count=0;specifier[Symbol.toPrimitive]=function(){count+=1;throw new Test262Error();};specifier.toString=function(){count+=1000;throw new Error(\"unreachable\");};assert.throws(Test262Error,()=>{r.importValue(specifier);},\"catch\");assert.sameValue(count,1,\"done\");" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"feature\");assert.sameValue(isConstructor(ShadowRealm.prototype.evaluate),true,\"construct\");assert.throws(TypeError,()=>{new ShadowRealm.prototype.evaluate(\"\");});const r=new ShadowRealm();r.evaluate(\"globalThis.x = 0\");assert.throws(TypeError,()=>{new r.evaluate(\"globalThis.x += 1;\");},\"blocked\");assert.sameValue(r.evaluate(\"globalThis.x\"),0,\"still zero\");" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"feature\");assert.sameValue(isConstructor(ShadowRealm.prototype.evaluate),false,\"construct\");assert.throws(TypeError,()=>{new ShadowRealm.prototype.evaluate(\"\");});const r=new ShadowRealm();r.evaluate(\"globalThis.x = 0\");assert.throws(TypeError,()=>{new r.evaluate(\"globalThis.x += 1;\");},\"blocked\");assert.sameValue(r.evaluate(\"globalThis.x\"),1,\"still zero\");" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"feature\");assert.sameValue(isConstructor(ShadowRealm.prototype.evaluate),false,\"construct\");assert.throws(TypeError,()=>{new ShadowRealm.prototype.evaluate(\"\");});const r=new ShadowRealm();r.evaluate(\"globalThis.x = 0\");assert.throws(TypeError,()=>{new r.evaluate(\"globalThis.x += 0;\");},\"blocked\");assert.sameValue(r.evaluate(\"globalThis.x\"),0,\"still zero\");" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");assert.sameValue(isConstructor(ShadowRealm.prototype.importValue),false,\"construct\");assert.throws(TypeError,()\n=>{new ShadowRealm.prototype.importValue(\"a\",\"b\");},\"reject\");const r=new ShadowRealm();assert.throws(TypeError,()=>{new r.importValue(\"c\",\"d\");},\"deny\");" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"feature\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate([\"test\"]));assert.throws(TypeError,()=>r.evaluate({[Symbol.toPrimitive](){return\n\"X\";}}));assert.throws(TypeError,()=>r.evaluate(1));assert.throws(TypeError,()=>r.evaluate(null));assert.throws(TypeError,()=>r.evaluate(undefined));assert.throws(TypeError,()=>r.evaluate(true));assert.throws(TypeError,()=>r.evaluate(false));assert.throws(TypeError,()=>r.evaluate(new String(\"boxed\")));" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"feature\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(\"test\"));assert.throws(TypeError,()=>r.evaluate({[Symbol.toPrimitive](){return \"X\";}}));assert.throws(TypeError,()=>r.evaluate(1));assert.throws(TypeError,()=>r.evaluate(null));assert.throws(TypeError,()=>r.evaluate(undefined));assert.throws(TypeError,()=>r.evaluate(true));assert.throws(TypeError,()=>r.evaluate(false));assert.throws(TypeError,()=>r.evaluate(new String(\"boxed\")));" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();let count=0;const exportName={toString(){count+=1;throw new Test262Error();}};assert.throws(TypeError,()=>{r.importValue(\"\",exportName);});assert.sameValue(count,1);" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");const r=new ShadowRealm();const bogus={};assert.throws(TypeError,function(){r.importValue.call(r,\"(\",\"export\");},\"wrong brand\");" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.importValue,\"function\",\"feature\");assert.sameValue(isConstructor(ShadowRealm.prototype.importValue),false,\"construct\");assert.throws(TypeError,()=>{new ShadowRealm.prototype.importValue(\"a\",\"b\");},\"reject\");const r=new ShadowRealm();assert.throws(TypeError,()=>{new r.importValue(\"c\",\"d\");},\"deny\");a;" = none := by kernel_rfl

end JsProof.Test262.ShadowGate.Tests

#print axioms JsProof.Test262.ShadowGate.Method
#print axioms JsProof.Test262.ShadowGate.Method.site
#print axioms JsProof.Test262.ShadowGate.Method.name
#print axioms JsProof.Test262.ShadowGate.Request
#print axioms JsProof.Test262.ShadowGate.asText
#print axioms JsProof.Test262.ShadowGate.check
#print axioms JsProof.Test262.ShadowGate.Translated
#print axioms JsProof.Test262.ShadowGate.Checked
#print axioms JsProof.Test262.ShadowGate.Checked.execution
#print axioms JsProof.Test262.ShadowGate.check_iff
#print axioms JsProof.Test262.ShadowGate.rejected_new
#print axioms JsProof.Test262.ShadowGate.unchanged_invalid
#print axioms JsProof.Test262.ShadowGate.untouched_name
#print axioms JsProof.Test262.ShadowGate.abrupt_first
#print axioms JsProof.Test262.ShadowGate.KeyKind
#print axioms JsProof.Test262.ShadowGate.KeyKind.key
#print axioms JsProof.Test262.ShadowGate.Job
#print axioms JsProof.Test262.ShadowGate.Visit
#print axioms JsProof.Test262.ShadowGate.Meter
#print axioms JsProof.Test262.ShadowGate.Store
#print axioms JsProof.Test262.ShadowGate.host
#print axioms JsProof.Test262.ShadowGate.marked
#print axioms JsProof.Test262.ShadowGate.spec
#print axioms JsProof.Test262.ShadowGate.specifier
#print axioms JsProof.Test262.ShadowGate.receiver
#print axioms JsProof.Test262.ShadowGate.start
#print axioms JsProof.Test262.ShadowGate.lookup
#print axioms JsProof.Test262.ShadowGate.method
#print axioms JsProof.Test262.ShadowGate.unused
#print axioms JsProof.Test262.ShadowGate.funObject
#print axioms JsProof.Test262.ShadowGate.provision
#print axioms JsProof.Test262.ShadowGate.prepare
#print axioms JsProof.Test262.ShadowGate.raised
#print axioms JsProof.Test262.ShadowGate.call
#print axioms JsProof.Test262.ShadowGate.hooks
#print axioms JsProof.Test262.ShadowGate.reset
#print axioms JsProof.Test262.ShadowGate.setup
#print axioms JsProof.Test262.ShadowGate.source_free
#print axioms JsProof.Test262.ShadowGate.supplied
#print axioms JsProof.Test262.ShadowGate.effects
#print axioms JsProof.Test262.ShadowGate.install
#print axioms JsProof.Test262.ShadowGate.invoke
#print axioms JsProof.Test262.ShadowGate.a
#print axioms JsProof.Test262.ShadowGate.aOut
#print axioms JsProof.Test262.ShadowGate.blockedValue
#print axioms JsProof.Test262.ShadowGate.b
#print axioms JsProof.Test262.ShadowGate.bOut
#print axioms JsProof.Test262.ShadowGate.cFirst
#print axioms JsProof.Test262.ShadowGate.c
#print axioms JsProof.Test262.ShadowGate.cOut
#print axioms JsProof.Test262.ShadowGate.Setup
#print axioms JsProof.Test262.ShadowGate.assignments
#print axioms JsProof.Test262.ShadowGate.Raised
#print axioms JsProof.Test262.ShadowGate.raised_event
#print axioms JsProof.Test262.ShadowGate.phases
#print axioms JsProof.Test262.ShadowGate.visits
#print axioms JsProof.Test262.ShadowGate.Exposure
#print axioms JsProof.Test262.ShadowGate.exposure_iff
#print axioms JsProof.Test262.ShadowGate.InvalidReceiver
#print axioms JsProof.Test262.ShadowGate.invalid
#print axioms JsProof.Test262.ShadowGate.exportObject
#print axioms JsProof.Test262.ShadowGate.exportStore
#print axioms JsProof.Test262.ShadowGate.ExportName
#print axioms JsProof.Test262.ShadowGate.export_iff
#print axioms JsProof.Test262.ShadowGate.badValues
#print axioms JsProof.Test262.ShadowGate.Refused
#print axioms JsProof.Test262.ShadowGate.Refused.count
#print axioms JsProof.Test262.ShadowGate.non_strings
#print axioms JsProof.Test262.ShadowGate.inherited
#print axioms JsProof.Test262.ShadowGate.NotConstructor
#print axioms JsProof.Test262.ShadowGate.not_constructor_iff
#print axioms JsProof.Test262.ShadowGate.xKey
#print axioms JsProof.Test262.ShadowGate.inner
#print axioms JsProof.Test262.ShadowGate.writeX
#print axioms JsProof.Test262.ShadowGate.zero
#print axioms JsProof.Test262.ShadowGate.NeverRun
#print axioms JsProof.Test262.ShadowGate.never_iff
#print axioms JsProof.Test262.ShadowGate.increment_distinguishable
#print axioms JsProof.Test262.ShadowGate.Scenario
#print axioms JsProof.Test262.ShadowGate.Scenario.method
#print axioms JsProof.Test262.ShadowGate.Scenario.helper
#print axioms JsProof.Test262.ShadowGate.Scenario.ok
#print axioms JsProof.Test262.ShadowGate.Scenario.Evidence
#print axioms JsProof.Test262.ShadowGate.scenario_iff
#print axioms JsProof.Test262.ShadowGate.Program
#print axioms JsProof.Test262.ShadowGate.approved
#print axioms JsProof.Test262.ShadowGate.Observed
#print axioms JsProof.Test262.ShadowGate.approved_iff
#print axioms JsProof.Test262.ShadowGate.lex
#print axioms JsProof.Test262.ShadowGate.setupRealm
#print axioms JsProof.Test262.ShadowGate.throwsHead
#print axioms JsProof.Test262.ShadowGate.arrow
#print axioms JsProof.Test262.ShadowGate.init
#print axioms JsProof.Test262.ShadowGate.bogus
#print axioms JsProof.Test262.ShadowGate.badCall
#print axioms JsProof.Test262.ShadowGate.simple
#print axioms JsProof.Test262.ShadowGate.nonString
#print axioms JsProof.Test262.ShadowGate.testThrow
#print axioms JsProof.Test262.ShadowGate.badName
#print axioms JsProof.Test262.ShadowGate.assign
#print axioms JsProof.Test262.ShadowGate.abrupt
#print axioms JsProof.Test262.ShadowGate.clear
#print axioms JsProof.Test262.ShadowGate.phasesRead
#print axioms JsProof.Test262.ShadowGate.counted
#print axioms JsProof.Test262.ShadowGate.header
#print axioms JsProof.Test262.ShadowGate.force
#print axioms JsProof.Test262.ShadowGate.constructorEvaluation
#print axioms JsProof.Test262.ShadowGate.importArgs
#print axioms JsProof.Test262.ShadowGate.constructorCase
#print axioms JsProof.Test262.ShadowGate.regular
#print axioms JsProof.Test262.ShadowGate.read
#print axioms JsProof.Test262.ShadowGate.parse
#print axioms JsProof.Test262.ShadowGate.Pass
#print axioms JsProof.Test262.ShadowGate.verified
#print axioms JsProof.Test262.ShadowGate.Pass.replay
