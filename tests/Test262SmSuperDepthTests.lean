import Test262SmSuperDepth
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperDepth.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=3;\nfor(let j=0;j<limit;j++) chain=class extends chain{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = some true := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=9007199254740991;\nfor(let j=0;j<limit;j++) chain=class extends chain{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = some true := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=9007199254740992;\nfor(let j=0;j<limit;j++) chain=class extends chain{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = none := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=3;\nfor(let j=0;j<limit;j++) chain=class extends chain{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seec\")" = some false := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=0;\nfor(let j=0;j<limit;j++) chain=class extends chain{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = none := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst chain=3;\nfor(let j=0;j<chain;j++) chain=class extends chain{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = none := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=3;\nfor(let j=0;j<limit;j++) chain=class extends base{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = none := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=base.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=3;\nfor(let j=0;j<limit;j++) chain=class extends chain{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = none := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=3;\nfor(let j=0;j<limit;j\n++) chain=class extends chain{constructor(){super()}}\nlet inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = none := by kernel_rfl
example : inspect "class base{constructor(){} testChain(){ this.baseCalled=true; }}\nclass middle extends base{constructor(){super()} testChain(){this.middleCalled=true;super.testChain()}}\nclass derived extends middle{constructor(){super()} testChain(){super.testChain();assert.sameValue(this.middleCalled,true); assert.sameValue(this.baseCalled,true)}}\nnew derived().testChain()\nfunction bootlegMiddle(){}\nbootlegMiddle.prototype=middle.prototype;\nnew class extends bootlegMiddle {constructor(){super();} testChain(){super.testChain();assert.sameValue(this.middleCalled,true);assert.sameValue(this.baseCalled,true)}}().testChain();\nbase.prototype.x='seed';\nlet chain=class extends base{constructor(){super()}}\nconst limit=3;\nfor(let j=0;j<limit;j++) chain=class extends chain{constructor(){super()}} let inst=new chain();\ninst.testChain();\nassert.sameValue(inst.baseCalled,true);\nassert.sameValue(inst.x,\"seed\")" = none := by kernel_rfl

end JsProof.Test262.SmSuperDepth.Tests

#print axioms JsProof.Test262.SmSuperDepth.lex
#print axioms JsProof.Test262.SmSuperDepth.Program
#print axioms JsProof.Test262.SmSuperDepth.line
#print axioms JsProof.Test262.SmSuperDepth.beginMethod
#print axioms JsProof.Test262.SmSuperDepth.writeFlag
#print axioms JsProof.Test262.SmSuperDepth.above
#print axioms JsProof.Test262.SmSuperDepth.assertFlag
#print axioms JsProof.Test262.SmSuperDepth.test
#print axioms JsProof.Test262.SmSuperDepth.invoke
#print axioms JsProof.Test262.SmSuperDepth.first
#print axioms JsProof.Test262.SmSuperDepth.alternate
#print axioms JsProof.Test262.SmSuperDepth.linkParent
#print axioms JsProof.Test262.SmSuperDepth.blocked
#print axioms JsProof.Test262.SmSuperDepth.parse
#print axioms JsProof.Test262.SmSuperDepth.proto
#print axioms JsProof.Test262.SmSuperDepth.testKey
#print axioms JsProof.Test262.SmSuperDepth.emptyHome
#print axioms JsProof.Test262.SmSuperDepth.home
#print axioms JsProof.Test262.SmSuperDepth.install
#print axioms JsProof.Test262.SmSuperDepth.start
#print axioms JsProof.Test262.SmSuperDepth.base0
#print axioms JsProof.Test262.SmSuperDepth.base
#print axioms JsProof.Test262.SmSuperDepth.middle0
#print axioms JsProof.Test262.SmSuperDepth.middle
#print axioms JsProof.Test262.SmSuperDepth.derived0
#print axioms JsProof.Test262.SmSuperDepth.derived
#print axioms JsProof.Test262.SmSuperDepth.born
#print axioms JsProof.Test262.SmSuperDepth.bornStage
#print axioms JsProof.Test262.SmSuperDepth.secondStage
#print axioms JsProof.Test262.SmSuperDepth.complete
#print axioms JsProof.Test262.SmSuperDepth.routed
#print axioms JsProof.Test262.SmSuperDepth.anonymous0
#print axioms JsProof.Test262.SmSuperDepth.anonymous
#print axioms JsProof.Test262.SmSuperDepth.second
#print axioms JsProof.Test262.SmSuperDepth.finishBoth
#print axioms JsProof.Test262.SmSuperDepth.root
#print axioms JsProof.Test262.SmSuperDepth.seeded
#print axioms JsProof.Test262.SmSuperDepth.Invokes
#print axioms JsProof.Test262.SmSuperDepth.Setup
#print axioms JsProof.Test262.SmSuperDepth.setup
#print axioms JsProof.Test262.SmSuperDepth.Rerouted
#print axioms JsProof.Test262.SmSuperDepth.rerouted
#print axioms JsProof.Test262.SmSuperDepth.seed
#print axioms JsProof.Test262.SmSuperDepth.saveFlag
#print axioms JsProof.Test262.SmSuperDepth.runBase
#print axioms JsProof.Test262.SmSuperDepth.inheritCall
#print axioms JsProof.Test262.SmSuperDepth.runMiddle
#print axioms JsProof.Test262.SmSuperDepth.Middle
#print axioms JsProof.Test262.SmSuperDepth.Base
#print axioms JsProof.Test262.SmSuperDepth.Seen
#print axioms JsProof.Test262.SmSuperDepth.Calls
#print axioms JsProof.Test262.SmSuperDepth.calls
#print axioms JsProof.Test262.SmSuperDepth.first_calls
#print axioms JsProof.Test262.SmSuperDepth.second_calls
#print axioms JsProof.Test262.SmSuperDepth.Height
#print axioms JsProof.Test262.SmSuperDepth.Chain
#print axioms JsProof.Test262.SmSuperDepth.Preserves
#print axioms JsProof.Test262.SmSuperDepth.Chain.frame
#print axioms JsProof.Test262.SmSuperDepth.ready
#print axioms JsProof.Test262.SmSuperDepth.Chain.read
#print axioms JsProof.Test262.SmSuperDepth.Current
#print axioms JsProof.Test262.SmSuperDepth.Current.Valid
#print axioms JsProof.Test262.SmSuperDepth.initial
#print axioms JsProof.Test262.SmSuperDepth.next
#print axioms JsProof.Test262.SmSuperDepth.Extends
#print axioms JsProof.Test262.SmSuperDepth.layer
#print axioms JsProof.Test262.SmSuperDepth.repeatStep
#print axioms JsProof.Test262.SmSuperDepth.Installed
#print axioms JsProof.Test262.SmSuperDepth.install_all
#print axioms JsProof.Test262.SmSuperDepth.baseInvoke
#print axioms JsProof.Test262.SmSuperDepth.CreatesOne
#print axioms JsProof.Test262.SmSuperDepth.Completes
#print axioms JsProof.Test262.SmSuperDepth.Descent
#print axioms JsProof.Test262.SmSuperDepth.Descent.result
#print axioms JsProof.Test262.SmSuperDepth.Chain.descend
#print axioms JsProof.Test262.SmSuperDepth.Constructed
#print axioms JsProof.Test262.SmSuperDepth.Chain.constructed
#print axioms JsProof.Test262.SmSuperDepth.field
#print axioms JsProof.Test262.SmSuperDepth.payload
#print axioms JsProof.Test262.SmSuperDepth.written
#print axioms JsProof.Test262.SmSuperDepth.finalHeap
#print axioms JsProof.Test262.SmSuperDepth.Chain.look
#print axioms JsProof.Test262.SmSuperDepth.Chain.member
#print axioms JsProof.Test262.SmSuperDepth.Chain.label
#print axioms JsProof.Test262.SmSuperDepth.Chain.absent
#print axioms JsProof.Test262.SmSuperDepth.Executed
#print axioms JsProof.Test262.SmSuperDepth.Chain.executed
#print axioms JsProof.Test262.SmSuperDepth.approved
#print axioms JsProof.Test262.SmSuperDepth.Observed
#print axioms JsProof.Test262.SmSuperDepth.Runs
#print axioms JsProof.Test262.SmSuperDepth.approved_iff
#print axioms JsProof.Test262.SmSuperDepth.Pass
#print axioms JsProof.Test262.SmSuperDepth.verified
#print axioms JsProof.Test262.SmSuperDepth.Pass.replay
