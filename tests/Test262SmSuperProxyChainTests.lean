import Test262SmSuperProxyChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperProxyChain.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"read\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"send\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(Object.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,child);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('method')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=g.eval(\"({method(){return this.__secretProp__}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),17)" = some true := by kernel_rfl
example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"read\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"else\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(Object.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,child);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('method')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=g.eval(\"({method(){return this.__secretProp__}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),17)" = some false := by kernel_rfl
example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"else\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"send\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(Object.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,child);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('method')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=g.eval(\"({method(){return this.__secretProp__}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),17)" = some false := by kernel_rfl
example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"read\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"send\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(Object.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,mid);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('method')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=g.eval(\"({method(){return this.__secretProp__}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),17)" = none := by kernel_rfl
example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"read\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"send\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(Object.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,child);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('other')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=g.eval(\"({method(){return this.__secretProp__}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),17)" = some false := by kernel_rfl
example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"read\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"send\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(Object.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,child);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('method')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=g.eval(\"({method(){return this.__secretProp__; evil();}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),17)" = some false := by kernel_rfl
example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"read\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"send\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(child.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,child);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('method')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=g.eval(\"({method(){return this.__secretProp__}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),17)" = none := by kernel_rfl
example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"read\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"send\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(Object.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,child);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('method')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=g.eval(\"({method(){return this.__secretProp__}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),18)" = some false := by kernel_rfl
example : inspect "class base{constructor(){}}\nlet midStaticHandler={}\nlet getterCalled,setterCalled;\nclass mid extends new Proxy(base,midStaticHandler){ constructor(){super()}\ntestSuperInProxy(){super.prop=\"send\";assert.sameValue(setterCalled,true);assert.sameValue(super.prop,\"read\");assert.sameValue(getterCalled,true)}}\nclass child extends mid{constructor(){super()}static testStaticLookups(){this.called=false;super.prop;assert.sameValue(this.called,true)}}\nlet midInstance=new mid()\nlet baseHandler={get(target,p,receiver){assert.sameValue(receiver,midInstance);getterCalled=true;return \"read\"},set(t,p,val,receiver){assert.sameValue(receiver,midInstance);assert.sameValue(val,\"send\");setterCalled=true;return true}}\nObject.setPrototypeOf(base.prototype,new Proxy(Object.prototype,baseHandler));\nlet childHandler={get(){throw \"read blocked\"},set(){throw \"write blocked\"}}\nObject.setPrototypeOf(child.prototype,new Proxy(mid.prototype,childHandler));\nmidInstance.testSuperInProxy();\nfunction midGet(target,p,receiver){assert.sameValue(receiver,child);receiver.called=true}\nmidStaticHandler.get=midGet;child.testStaticLookups();\nassert.sameValue(new Proxy(({method(){return super.hasOwnProperty(\"method\")}}),{}).method(),true)\nvar g=$262.createRealm().global;\nvar wrappedSuper=g.eval(\"({method(){return super.hasOwnProperty('method')}})\");\nassert.sameValue(wrappedSuper.method(),true)\nvar wrappedBase=eval(\"({method(){return this.__secretProp__}})\");\nvar unwrappedDerived={__secretProp__:17,method(){return super.method()}}\nObject.setPrototypeOf(unwrappedDerived,wrappedBase);\nassert.sameValue(unwrappedDerived.method(),17)" = none := by kernel_rfl

end JsProof.Test262.SmSuperProxyChain.Tests

#print axioms JsProof.Test262.SmSuperProxyChain.lex
#print axioms JsProof.Test262.SmSuperProxyChain.line
#print axioms JsProof.Test262.SmSuperProxyChain.assertion
#print axioms JsProof.Test262.SmSuperProxyChain.returned
#print axioms JsProof.Test262.SmSuperProxyChain.thrown
#print axioms JsProof.Test262.SmSuperProxyChain.Claims
#print axioms JsProof.Test262.SmSuperProxyChain.classes
#print axioms JsProof.Test262.SmSuperProxyChain.attach
#print axioms JsProof.Test262.SmSuperProxyChain.checkReceiver
#print axioms JsProof.Test262.SmSuperProxyChain.baseMethods
#print axioms JsProof.Test262.SmSuperProxyChain.client
#print axioms JsProof.Test262.SmSuperProxyChain.Task
#print axioms JsProof.Test262.SmSuperProxyChain.Program
#print axioms JsProof.Test262.SmSuperProxyChain.member
#print axioms JsProof.Test262.SmSuperProxyChain.body
#print axioms JsProof.Test262.SmSuperProxyChain.command
#print axioms JsProof.Test262.SmSuperProxyChain.decode
#print axioms JsProof.Test262.SmSuperProxyChain.Parsed
#print axioms JsProof.Test262.SmSuperProxyChain.decode_iff
#print axioms JsProof.Test262.SmSuperProxyChain.imported
#print axioms JsProof.Test262.SmSuperProxyChain.localRead
#print axioms JsProof.Test262.SmSuperProxyChain.parse
#print axioms JsProof.Test262.SmSuperProxyChain.links
#print axioms JsProof.Test262.SmSuperProxyChain.enabled
#print axioms JsProof.Test262.SmSuperProxyChain.lookup
#print axioms JsProof.Test262.SmSuperProxyChain.query
#print axioms JsProof.Test262.SmSuperProxyChain.root
#print axioms JsProof.Test262.SmSuperProxyChain.realm
#print axioms JsProof.Test262.SmSuperProxyChain.declared
#print axioms JsProof.Test262.SmSuperProxyChain.parent
#print axioms JsProof.Test262.SmSuperProxyChain.empty
#print axioms JsProof.Test262.SmSuperProxyChain.hosted
#print axioms JsProof.Test262.SmSuperProxyChain.mid0
#print axioms JsProof.Test262.SmSuperProxyChain.midProto
#print axioms JsProof.Test262.SmSuperProxyChain.mid
#print axioms JsProof.Test262.SmSuperProxyChain.child0
#print axioms JsProof.Test262.SmSuperProxyChain.childStatic
#print axioms JsProof.Test262.SmSuperProxyChain.child
#print axioms JsProof.Test262.SmSuperProxyChain.born
#print axioms JsProof.Test262.SmSuperProxyChain.heritage
#print axioms JsProof.Test262.SmSuperProxyChain.proxyHeritage
#print axioms JsProof.Test262.SmSuperProxyChain.machine
#print axioms JsProof.Test262.SmSuperProxyChain.build
#print axioms JsProof.Test262.SmSuperProxyChain.Created
#print axioms JsProof.Test262.SmSuperProxyChain.created
#print axioms JsProof.Test262.SmSuperProxyChain.handler
#print axioms JsProof.Test262.SmSuperProxyChain.a
#print axioms JsProof.Test262.SmSuperProxyChain.first
#print axioms JsProof.Test262.SmSuperProxyChain.b
#print axioms JsProof.Test262.SmSuperProxyChain.ready
#print axioms JsProof.Test262.SmSuperProxyChain.prop
#print axioms JsProof.Test262.SmSuperProxyChain.called
#print axioms JsProof.Test262.SmSuperProxyChain.text
#print axioms JsProof.Test262.SmSuperProxyChain.Attached
#print axioms JsProof.Test262.SmSuperProxyChain.attached
#print axioms JsProof.Test262.SmSuperProxyChain.Event
#print axioms JsProof.Test262.SmSuperProxyChain.Flags
#print axioms JsProof.Test262.SmSuperProxyChain.State
#print axioms JsProof.Test262.SmSuperProxyChain.initial
#print axioms JsProof.Test262.SmSuperProxyChain.afterSet
#print axioms JsProof.Test262.SmSuperProxyChain.afterGet
#print axioms JsProof.Test262.SmSuperProxyChain.sent
#print axioms JsProof.Test262.SmSuperProxyChain.done
#print axioms JsProof.Test262.SmSuperProxyChain.closed
#print axioms JsProof.Test262.SmSuperProxyChain.change
#print axioms JsProof.Test262.SmSuperProxyChain.onGet
#print axioms JsProof.Test262.SmSuperProxyChain.onSet
#print axioms JsProof.Test262.SmSuperProxyChain.applyHandler
#print axioms JsProof.Test262.SmSuperProxyChain.traps
#print axioms JsProof.Test262.SmSuperProxyChain.seek
#print axioms JsProof.Test262.SmSuperProxyChain.Reaches
#print axioms JsProof.Test262.SmSuperProxyChain.seek_iff
#print axioms JsProof.Test262.SmSuperProxyChain.readVia
#print axioms JsProof.Test262.SmSuperProxyChain.writeVia
#print axioms JsProof.Test262.SmSuperProxyChain.lookupSuper
#print axioms JsProof.Test262.SmSuperProxyChain.Dispatch
#print axioms JsProof.Test262.SmSuperProxyChain.assign
#print axioms JsProof.Test262.SmSuperProxyChain.retrieve
#print axioms JsProof.Test262.SmSuperProxyChain.reached
#print axioms JsProof.Test262.SmSuperProxyChain.missing
#print axioms JsProof.Test262.SmSuperProxyChain.changed
#print axioms JsProof.Test262.SmSuperProxyChain.reset
#print axioms JsProof.Test262.SmSuperProxyChain.finished
#print axioms JsProof.Test262.SmSuperProxyChain.InstanceSteps
#print axioms JsProof.Test262.SmSuperProxyChain.instance_steps
#print axioms JsProof.Test262.SmSuperProxyChain.StaticSteps
#print axioms JsProof.Test262.SmSuperProxyChain.static_steps
#print axioms JsProof.Test262.SmSuperProxyChain.view
#print axioms JsProof.Test262.SmSuperProxyChain.name
#print axioms JsProof.Test262.SmSuperProxyChain.target
#print axioms JsProof.Test262.SmSuperProxyChain.targetHeap
#print axioms JsProof.Test262.SmSuperProxyChain.localHeap
#print axioms JsProof.Test262.SmSuperProxyChain.methodHook
#print axioms JsProof.Test262.SmSuperProxyChain.transparent
#print axioms JsProof.Test262.SmSuperProxyChain.preserves
#print axioms JsProof.Test262.SmSuperProxyChain.same_receiver
#print axioms JsProof.Test262.SmSuperProxyChain.has
#print axioms JsProof.Test262.SmSuperProxyChain.runOwn
#print axioms JsProof.Test262.SmSuperProxyChain.Local
#print axioms JsProof.Test262.SmSuperProxyChain.local_steps
#print axioms JsProof.Test262.SmSuperProxyChain.realm2
#print axioms JsProof.Test262.SmSuperProxyChain.literal
#print axioms JsProof.Test262.SmSuperProxyChain.create
#print axioms JsProof.Test262.SmSuperProxyChain.owned
#print axioms JsProof.Test262.SmSuperProxyChain.wrapped
#print axioms JsProof.Test262.SmSuperProxyChain.engine
#print axioms JsProof.Test262.SmSuperProxyChain.Evaluated
#print axioms JsProof.Test262.SmSuperProxyChain.evaluated
#print axioms JsProof.Test262.SmSuperProxyChain.Imported
#print axioms JsProof.Test262.SmSuperProxyChain.imported_ok
#print axioms JsProof.Test262.SmSuperProxyChain.secret
#print axioms JsProof.Test262.SmSuperProxyChain.one
#print axioms JsProof.Test262.SmSuperProxyChain.two
#print axioms JsProof.Test262.SmSuperProxyChain.middle
#print axioms JsProof.Test262.SmSuperProxyChain.layered
#print axioms JsProof.Test262.SmSuperProxyChain.finalHeap
#print axioms JsProof.Test262.SmSuperProxyChain.readSecret
#print axioms JsProof.Test262.SmSuperProxyChain.callSecret
#print axioms JsProof.Test262.SmSuperProxyChain.Result
#print axioms JsProof.Test262.SmSuperProxyChain.result
#print axioms JsProof.Test262.SmSuperProxyChain.matched
#print axioms JsProof.Test262.SmSuperProxyChain.approved
#print axioms JsProof.Test262.SmSuperProxyChain.Runs
#print axioms JsProof.Test262.SmSuperProxyChain.approved_iff
#print axioms JsProof.Test262.SmSuperProxyChain.Pass
#print axioms JsProof.Test262.SmSuperProxyChain.verified
#print axioms JsProof.Test262.SmSuperProxyChain.Pass.replay
