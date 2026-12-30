import Test262SmClassConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassConstruct.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var called=false;class h0{constructor(x){assert.sameValue(x,9);called=true;}}new h0(9);assert.sameValue(called,true);called=false;var h1=class{before(){}constructor(){called=true;}};new h1();assert.sameValue(called,true);called=false;class h2{[\"constructor\"](){throw new Error('wrong')}constructor(){called=true;}}new h2();assert.sameValue(called,true);called=false;var h3=class{constructor(){called=true;}extra(){}};new h3();assert.sameValue(called,true);called=false;class h4{constructor(){called=true;}}new h4();assert.sameValue(called,true);called=false;var h5=class{[\"constructor\"](){throw new Error('wrong')}constructor(){called=true;}};new h5();assert.sameValue(called,true);called=false;class h6{constructor(){called=true;}}new h6();assert.sameValue(called,true);called=false;var h7=class{constructor(){called=true;}};new h7();assert.sameValue(called,true);" = some true := by kernel_rfl
example : inspect "var called=false;class h0{constructor(x){assert.sameValue(x,9);called=true;}}new h0(6);assert.sameValue(called,true);called=false;var h1=class{before(){}constructor(){called=true;}};new h1();assert.sameValue(called,true);called=false;class h2{[\"constructor\"](){throw new Error('wrong')}constructor(){called=true;}}new h2();assert.sameValue(called,true);called=false;var h3=class{constructor(){called=true;}extra(){}};new h3();assert.sameValue(called,true);called=false;class h4{constructor(){called=true;}}new h4();assert.sameValue(called,true);called=false;var h5=class{[\"constructor\"](){throw new Error('wrong')}constructor(){called=true;}};new h5();assert.sameValue(called,true);called=false;class h6{constructor(){called=true;}}new h6();assert.sameValue(called,true);called=false;var h7=class{constructor(){called=true;}};new h7();assert.sameValue(called,true);" = some false := by kernel_rfl
example : inspect "var called=false;class h0{constructor(x){assert.sameValue(x,9);called=true;}}new h0(9);assert.sameValue(called,true);called=false;var h1=class{before(){}constructor(){called=true;}};new h1();assert.sameValue(called,true);called=false;class h2{[\"constructor\"](){throw new Error('wrong')}constructor(){called=true;}}new h2();assert.sameValue(called,true);called=false;var h3=class{constructor(){called=true;}extra(){}};new h3();assert.sameValue(called,true);called=false;class h4{constructor(){}constructor(){called=true;}}new h4();assert.sameValue(called,true);called=false;var h5=class{[\"constructor\"](){throw new Error('wrong')}constructor(){called=true;}};new h5();assert.sameValue(called,true);called=false;class h6{constructor(){called=true;}}new h6();assert.sameValue(called,true);called=false;var h7=class{constructor(){called=true;}};new h7();assert.sameValue(called,true);" = none := by kernel_rfl
example : inspect "class base {static sMethod(){return 10}get answer(){return 66}method(){return 5}*gen(){return 7}}assert.sameValue(Object.getPrototypeOf(new base()),base.prototype);assert.sameValue(new base().method(),5);assert.sameValue(new base().gen().next().value,7);assert.sameValue(base.sMethod(),10);assert.sameValue(new base().answer,66);" = some true := by kernel_rfl
example : inspect "class base {static sMethod(){return 10}get answer(){return 66}method(){return 5}*gen(){return 7}}assert.sameValue(Object.getPrototypeOf(new base()),base.prototype);assert.sameValue(new base().method(),5);assert.sameValue(new base().gen().next().value,6);assert.sameValue(base.sMethod(),10);assert.sameValue(new base().answer,66);" = some false := by kernel_rfl
example : inspect "class base {static sMethod(){return 10}get answer(){return 66}method(){return 5}*gen(){return 7}}assert.sameValue(Object.getPrototypeOf(new base()),base.prototype);assert.sameValue(new base().method(),5);assert.sameValue(new base().gen().next().value,7);assert.sameValue(base.sMethod(),10);assert.sameValue(new base().answer,67);" = some false := by kernel_rfl
example : inspect "class base {static sMethod(){return 10}get answer(){return 66}method(){return 5}gen(){return 7}}assert.sameValue(Object.getPrototypeOf(new base()),base.prototype);assert.sameValue(new base().method(),5);assert.sameValue(new base().gen().next().value,7);assert.sameValue(base.sMethod(),10);assert.sameValue(new base().answer,66);" = some false := by kernel_rfl
example : inspect "class base {sMethod(){return 10}get answer(){return 66}method(){return 5}*gen(){return 7}}assert.sameValue(Object.getPrototypeOf(new base()),base.prototype);assert.sameValue(new base().method(),5);assert.sameValue(new base().gen().next().value,7);assert.sameValue(base.sMethod(),10);assert.sameValue(new base().answer,66);" = some false := by kernel_rfl
example : inspect "class base {static sMethod(){return 10}get answer(){return 66}method(){return 5}*gen(){return\n7}}assert.sameValue(Object.getPrototypeOf(new base()),base.prototype);assert.sameValue(new base().method(),5);assert.sameValue(new base().gen().next().value,7);assert.sameValue(base.sMethod(),10);assert.sameValue(new base().answer,66);" = none := by kernel_rfl

end JsProof.Test262.SmClassConstruct.Tests

#print axioms JsProof.Test262.SmClassConstruct.lex
#print axioms JsProof.Test262.SmClassConstruct.piece
#print axioms JsProof.Test262.SmClassConstruct.scheme
#print axioms JsProof.Test262.SmClassConstruct.Trial
#print axioms JsProof.Test262.SmClassConstruct.Claims
#print axioms JsProof.Test262.SmClassConstruct.Program
#print axioms JsProof.Test262.SmClassConstruct.binding
#print axioms JsProof.Test262.SmClassConstruct.actual
#print axioms JsProof.Test262.SmClassConstruct.distractions
#print axioms JsProof.Test262.SmClassConstruct.trial
#print axioms JsProof.Test262.SmClassConstruct.trials
#print axioms JsProof.Test262.SmClassConstruct.expected
#print axioms JsProof.Test262.SmClassConstruct.create
#print axioms JsProof.Test262.SmClassConstruct.returns
#print axioms JsProof.Test262.SmClassConstruct.defaultClass
#print axioms JsProof.Test262.SmClassConstruct.parse
#print axioms JsProof.Test262.SmClassConstruct.cell
#print axioms JsProof.Test262.SmClassConstruct.slot
#print axioms JsProof.Test262.SmClassConstruct.global
#print axioms JsProof.Test262.SmClassConstruct.initial
#print axioms JsProof.Test262.SmClassConstruct.visible
#print axioms JsProof.Test262.SmClassConstruct.assign
#print axioms JsProof.Test262.SmClassConstruct.Assigned
#print axioms JsProof.Test262.SmClassConstruct.assign_iff
#print axioms JsProof.Test262.SmClassConstruct.check
#print axioms JsProof.Test262.SmClassConstruct.Checked
#print axioms JsProof.Test262.SmClassConstruct.check_iff
#print axioms JsProof.Test262.SmClassConstruct.body
#print axioms JsProof.Test262.SmClassConstruct.body_iff
#print axioms JsProof.Test262.SmClassConstruct.Built
#print axioms JsProof.Test262.SmClassConstruct.Built.effects
#print axioms JsProof.Test262.SmClassConstruct.masked
#print axioms JsProof.Test262.SmClassConstruct.visibleField
#print axioms JsProof.Test262.SmClassConstruct.act
#print axioms JsProof.Test262.SmClassConstruct.Acted
#print axioms JsProof.Test262.SmClassConstruct.act_iff
#print axioms JsProof.Test262.SmClassConstruct.Acted.disjoint
#print axioms JsProof.Test262.SmClassConstruct.sequence
#print axioms JsProof.Test262.SmClassConstruct.Sequence
#print axioms JsProof.Test262.SmClassConstruct.sequence_iff
#print axioms JsProof.Test262.SmClassConstruct.Activation
#print axioms JsProof.Test262.SmClassConstruct.done
#print axioms JsProof.Test262.SmClassConstruct.running
#print axioms JsProof.Test262.SmClassConstruct.transition
#print axioms JsProof.Test262.SmClassConstruct.resume
#print axioms JsProof.Test262.SmClassConstruct.instanceObject
#print axioms JsProof.Test262.SmClassConstruct.emit
#print axioms JsProof.Test262.SmClassConstruct.generate
#print axioms JsProof.Test262.SmClassConstruct.Generated
#print axioms JsProof.Test262.SmClassConstruct.generate_iff
#print axioms JsProof.Test262.SmClassConstruct.Generated.returns
#print axioms JsProof.Test262.SmClassConstruct.classId
#print axioms JsProof.Test262.SmClassConstruct.instantiate
#print axioms JsProof.Test262.SmClassConstruct.Created
#print axioms JsProof.Test262.SmClassConstruct.instantiate_iff
#print axioms JsProof.Test262.SmClassConstruct.Created.inherited
#print axioms JsProof.Test262.SmClassConstruct.bodyOf
#print axioms JsProof.Test262.SmClassConstruct.Found
#print axioms JsProof.Test262.SmClassConstruct.given
#print axioms JsProof.Test262.SmClassConstruct.bodyOf_iff
#print axioms JsProof.Test262.SmClassConstruct.invoke
#print axioms JsProof.Test262.SmClassConstruct.Invoked
#print axioms JsProof.Test262.SmClassConstruct.invoke_iff
#print axioms JsProof.Test262.SmClassConstruct.Invoked.receiver
#print axioms JsProof.Test262.SmClassConstruct.getters
#print axioms JsProof.Test262.SmClassConstruct.getter
#print axioms JsProof.Test262.SmClassConstruct.protoId
#print axioms JsProof.Test262.SmClassConstruct.createOne
#print axioms JsProof.Test262.SmClassConstruct.Instance
#print axioms JsProof.Test262.SmClassConstruct.Instance.links
#print axioms JsProof.Test262.SmClassConstruct.createOne_iff
#print axioms JsProof.Test262.SmClassConstruct.answer
#print axioms JsProof.Test262.SmClassConstruct.Answered
#print axioms JsProof.Test262.SmClassConstruct.answer_iff
#print axioms JsProof.Test262.SmClassConstruct.Answered.accessed
#print axioms JsProof.Test262.SmClassConstruct.ordinary
#print axioms JsProof.Test262.SmClassConstruct.Ordinary
#print axioms JsProof.Test262.SmClassConstruct.ordinary_iff
#print axioms JsProof.Test262.SmClassConstruct.implicitRun
#print axioms JsProof.Test262.SmClassConstruct.ImplicitRun
#print axioms JsProof.Test262.SmClassConstruct.implicitRun_iff
#print axioms JsProof.Test262.SmClassConstruct.ImplicitRun.calls
#print axioms JsProof.Test262.SmClassConstruct.run
#print axioms JsProof.Test262.SmClassConstruct.Executes
#print axioms JsProof.Test262.SmClassConstruct.run_iff
#print axioms JsProof.Test262.SmClassConstruct.Executes.unique
#print axioms JsProof.Test262.SmClassConstruct.approved
#print axioms JsProof.Test262.SmClassConstruct.Runs
#print axioms JsProof.Test262.SmClassConstruct.approved_iff
#print axioms JsProof.Test262.SmClassConstruct.Pass
#print axioms JsProof.Test262.SmClassConstruct.verified
#print axioms JsProof.Test262.SmClassConstruct.Pass.replay
