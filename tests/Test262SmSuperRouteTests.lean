import Test262SmSuperRoute
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperRoute.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨7,3,7,7,7⟩ = false := by kernel_rfl
example : approved ⟨3,7,7,7,7⟩ = false := by kernel_rfl
example : approved ⟨7,7,6,7,7⟩ = false := by kernel_rfl
example : approved ⟨7,7,7,6,7⟩ = false := by kernel_rfl
example : approved ⟨7,7,7,7,6⟩ = false := by kernel_rfl
example : validates 7 (CallTarget.enter 10 12 [.object 12,GeneratorMeta.num 7] none) = true := by kernel_rfl
example : validates 7 (CallTarget.enter 10 10 [.object 12,GeneratorMeta.num 7] none) = false := by kernel_rfl
example : validates 7 (CallTarget.enter 10 12 [GeneratorMeta.num 7,.object 12] none) = false := by kernel_rfl
example : gate (before initial) true (wrapped initial) [.object 15,GeneratorMeta.num 7] = false := by kernel_rfl
example : (scenarios ⟨7,7,7,7,7⟩).map (fun h => h.nodes.length) = some 48 := by kernel_rfl
example : inspect "function testBase(base){\n class instance extends base {constructor(inst,one){super(inst,one);}}\n let inst=new instance(instance,7);\n assert.sameValue(Object.getPrototypeOf(inst),instance.prototype);\n assert.sameValue(inst.calledBase,true);\n class defaultInstance extends base {}\n let defInst=new defaultInstance(defaultInstance,7);\n assert.sameValue(Object.getPrototypeOf(defInst),defaultInstance.prototype);\n assert.sameValue(defInst.calledBase,true);\n}\nclass base{constructor(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);this.calledBase=true;}}\ntestBase(base);\ntestBase(class extends base{constructor(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);super(nt,one);}});\nfunction baseFunc(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);this.calledBase=true;}\ntestBase(baseFunc);\nlet handler={};let p=new Proxy(baseFunc,handler);testBase(p);\nhandler.construct=(target,args,nt)=>Reflect.construct(target,args,nt);\ntestBase(p);" = some true := by kernel_rfl
example : inspect "function testBase(base){\n class instance extends base {constructor(inst,one){super(one,inst);}}\n let inst=new instance(instance,7);\n assert.sameValue(Object.getPrototypeOf(inst),instance.prototype);\n assert.sameValue(inst.calledBase,true);\n class defaultInstance extends base {}\n let defInst=new defaultInstance(defaultInstance,7);\n assert.sameValue(Object.getPrototypeOf(defInst),defaultInstance.prototype);\n assert.sameValue(defInst.calledBase,true);\n}\nclass base{constructor(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);this.calledBase=true;}}\ntestBase(base);\ntestBase(class extends base{constructor(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);super(nt,one);}});\nfunction baseFunc(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);this.calledBase=true;}\ntestBase(baseFunc);\nlet handler={};let p=new Proxy(baseFunc,handler);testBase(p);\nhandler.construct=(target,args,nt)=>Reflect.construct(target,args,nt);\ntestBase(p);" = none := by kernel_rfl
example : inspect "function testBase(base){\n class instance extends base {constructor(inst,one){super(inst,one);}}\n let inst=new instance(instance,7);\n assert.sameValue(Object.getPrototypeOf(inst),instance.prototype);\n assert.sameValue(inst.calledBase,true);\n class defaultInstance extends base {}\n let defInst=new defaultInstance(defaultInstance,7);\n assert.sameValue(Object.getPrototypeOf(defInst),defaultInstance.prototype);\n assert.sameValue(defInst.calledBase,true);\n}\nclass base{constructor(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);this.calledBase=true;}}\ntestBase(base);\ntestBase(class extends base{constructor(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);super(nt,one);}});\nfunction baseFunc(nt,one){assert.sameValue(new.target,nt);assert.sameValue(one,7);this.calledBase=true;}\ntestBase(baseFunc);\nlet handler={};let p=new Proxy(baseFunc,handler);testBase(p);\nhandler.construct=(target,args,nt)=>Reflect.construct(target,args);\ntestBase(p);" = none := by kernel_rfl

end JsProof.Test262.SmSuperRoute.Tests

#print axioms JsProof.Test262.SmSuperRoute.lex
#print axioms JsProof.Test262.SmSuperRoute.scheme
#print axioms JsProof.Test262.SmSuperRoute.piece
#print axioms JsProof.Test262.SmSuperRoute.Program
#print axioms JsProof.Test262.SmSuperRoute.compare
#print axioms JsProof.Test262.SmSuperRoute.params
#print axioms JsProof.Test262.SmSuperRoute.beginCtor
#print axioms JsProof.Test262.SmSuperRoute.init
#print axioms JsProof.Test262.SmSuperRoute.observation
#print axioms JsProof.Test262.SmSuperRoute.trial
#print axioms JsProof.Test262.SmSuperRoute.parse
#print axioms JsProof.Test262.SmSuperRoute.validates
#print axioms JsProof.Test262.SmSuperRoute.Validated
#print axioms JsProof.Test262.SmSuperRoute.validates_iff
#print axioms JsProof.Test262.SmSuperRoute.code
#print axioms JsProof.Test262.SmSuperRoute.plain
#print axioms JsProof.Test262.SmSuperRoute.Built
#print axioms JsProof.Test262.SmSuperRoute.plain_iff
#print axioms JsProof.Test262.SmSuperRoute.Built.post
#print axioms JsProof.Test262.SmSuperRoute.intermediate
#print axioms JsProof.Test262.SmSuperRoute.Through
#print axioms JsProof.Test262.SmSuperRoute.through_iff
#print axioms JsProof.Test262.SmSuperRoute.Through.received
#print axioms JsProof.Test262.SmSuperRoute.Wrap
#print axioms JsProof.Test262.SmSuperRoute.Wrap.proxy
#print axioms JsProof.Test262.SmSuperRoute.Wrap.links
#print axioms JsProof.Test262.SmSuperRoute.Wrap.method
#print axioms JsProof.Test262.SmSuperRoute.Wrap.query
#print axioms JsProof.Test262.SmSuperRoute.direct
#print axioms JsProof.Test262.SmSuperRoute.direct_iff
#print axioms JsProof.Test262.SmSuperRoute.enabled
#print axioms JsProof.Test262.SmSuperRoute.targetMachine
#print axioms JsProof.Test262.SmSuperRoute.arrow
#print axioms JsProof.Test262.SmSuperRoute.machine
#print axioms JsProof.Test262.SmSuperRoute.result
#print axioms JsProof.Test262.SmSuperRoute.isLive
#print axioms JsProof.Test262.SmSuperRoute.isTarget
#print axioms JsProof.Test262.SmSuperRoute.forwarded
#print axioms JsProof.Test262.SmSuperRoute.site
#print axioms JsProof.Test262.SmSuperRoute.reflected
#print axioms JsProof.Test262.SmSuperRoute.trapped
#print axioms JsProof.Test262.SmSuperRoute.absent
#print axioms JsProof.Test262.SmSuperRoute.no_hook
#print axioms JsProof.Test262.SmSuperRoute.gate
#print axioms JsProof.Test262.SmSuperRoute.forwardedHeap
#print axioms JsProof.Test262.SmSuperRoute.dispatch
#print axioms JsProof.Test262.SmSuperRoute.Route
#print axioms JsProof.Test262.SmSuperRoute.Route.parent
#print axioms JsProof.Test262.SmSuperRoute.Route.target
#print axioms JsProof.Test262.SmSuperRoute.Route.build
#print axioms JsProof.Test262.SmSuperRoute.Performed
#print axioms JsProof.Test262.SmSuperRoute.build_iff
#print axioms JsProof.Test262.SmSuperRoute.Route.function
#print axioms JsProof.Test262.SmSuperRoute.Route.expected
#print axioms JsProof.Test262.SmSuperRoute.Performed.arguments
#print axioms JsProof.Test262.SmSuperRoute.Route.kind
#print axioms JsProof.Test262.SmSuperRoute.Route.read
#print axioms JsProof.Test262.SmSuperRoute.extra
#print axioms JsProof.Test262.SmSuperRoute.extendsReady
#print axioms JsProof.Test262.SmSuperRoute.read_at
#print axioms JsProof.Test262.SmSuperRoute.prototype
#print axioms JsProof.Test262.SmSuperRoute.Route.parentPair
#print axioms JsProof.Test262.SmSuperRoute.Route.ops
#print axioms JsProof.Test262.SmSuperRoute.constructor
#print axioms JsProof.Test262.SmSuperRoute.selected
#print axioms JsProof.Test262.SmSuperRoute.name
#print axioms JsProof.Test262.SmSuperRoute.arity
#print axioms JsProof.Test262.SmSuperRoute.child
#print axioms JsProof.Test262.SmSuperRoute.fresh
#print axioms JsProof.Test262.SmSuperRoute.parent_read
#print axioms JsProof.Test262.SmSuperRoute.plan
#print axioms JsProof.Test262.SmSuperRoute.resolved
#print axioms JsProof.Test262.SmSuperRoute.input
#print axioms JsProof.Test262.SmSuperRoute.matchesPrototype
#print axioms JsProof.Test262.SmSuperRoute.SamePrototype
#print axioms JsProof.Test262.SmSuperRoute.same_iff
#print axioms JsProof.Test262.SmSuperRoute.SamePrototype.reads
#print axioms JsProof.Test262.SmSuperRoute.runTrial
#print axioms JsProof.Test262.SmSuperRoute.Trial
#print axioms JsProof.Test262.SmSuperRoute.runTrial_iff
#print axioms JsProof.Test262.SmSuperRoute.Trial.execution
#print axioms JsProof.Test262.SmSuperRoute.testBase
#print axioms JsProof.Test262.SmSuperRoute.Tested
#print axioms JsProof.Test262.SmSuperRoute.tested_iff
#print axioms JsProof.Test262.SmSuperRoute.top
#print axioms JsProof.Test262.SmSuperRoute.hoisted
#print axioms JsProof.Test262.SmSuperRoute.initial
#print axioms JsProof.Test262.SmSuperRoute.ordinary
#print axioms JsProof.Test262.SmSuperRoute.base
#print axioms JsProof.Test262.SmSuperRoute.bindings
#print axioms JsProof.Test262.SmSuperRoute.handler
#print axioms JsProof.Test262.SmSuperRoute.wrapped
#print axioms JsProof.Test262.SmSuperRoute.before
#print axioms JsProof.Test262.SmSuperRoute.after
#print axioms JsProof.Test262.SmSuperRoute.live
#print axioms JsProof.Test262.SmSuperRoute.trapObject
#print axioms JsProof.Test262.SmSuperRoute.withTrap
#print axioms JsProof.Test262.SmSuperRoute.install
#print axioms JsProof.Test262.SmSuperRoute.Installed
#print axioms JsProof.Test262.SmSuperRoute.install_iff
#print axioms JsProof.Test262.SmSuperRoute.scenarios
#print axioms JsProof.Test262.SmSuperRoute.History
#print axioms JsProof.Test262.SmSuperRoute.scenarios_iff
#print axioms JsProof.Test262.SmSuperRoute.approved
#print axioms JsProof.Test262.SmSuperRoute.Runs
#print axioms JsProof.Test262.SmSuperRoute.approved_iff
#print axioms JsProof.Test262.SmSuperRoute.preserves_target
#print axioms JsProof.Test262.SmSuperRoute.Pass
#print axioms JsProof.Test262.SmSuperRoute.verified
#print axioms JsProof.Test262.SmSuperRoute.Pass.replay
