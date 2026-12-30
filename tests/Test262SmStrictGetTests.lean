import Test262SmStrictGet
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictGet.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,value);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = some true := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"wrong\");assert.sameValue(receiver,value);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = some false := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,value);return \"else\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = some false := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,value);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"absent\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = some false := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use\\x20strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,value);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = none := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,value);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return\n\"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = none := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,target);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = none := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}}) assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,value);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = none := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter2],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,value);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = none := by kernel_rfl
example : inspect "let primitives=[26,true,\"tex\",Symbol()]\nlet getter=\"getter\";let getter2=\"getter2\";let key=\"key\";for(let value of primitives){let prototype=Object.getPrototypeOf(value);Object.defineProperty(prototype,\"getter\",{get:function(){\"use strict\";assert.sameValue(this,value);return \"primary\";}})\nassert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");let proxy=new Proxy({},{get(target,property,receiver){assert.sameValue(property,\"key\");assert.sameValue(receiver,value);return \"trap\";}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.key,\"trap\");assert.sameValue(value[key],\"trap\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");proxy=new Proxy({get getter2(){\"use strict\";assert.sameValue(this,value);return \"nested\";}},{get(){}});Object.setPrototypeOf(prototype,proxy);assert.sameValue(value.getter2,\"nested\");assert.sameValue(value[getter2],\"nested\");assert.sameValue(value.getter,\"primary\");assert.sameValue(value[getter],\"primary\");}" = none := by kernel_rfl

end JsProof.Test262.SmStrictGet.Tests

#print axioms JsProof.Test262.SmStrictGet.lex
#print axioms JsProof.Test262.SmStrictGet.piece
#print axioms JsProof.Test262.SmStrictGet.scheme
#print axioms JsProof.Test262.SmStrictGet.Pair
#print axioms JsProof.Test262.SmStrictGet.Body
#print axioms JsProof.Test262.SmStrictGet.Program
#print axioms JsProof.Test262.SmStrictGet.side
#print axioms JsProof.Test262.SmStrictGet.textEnd
#print axioms JsProof.Test262.SmStrictGet.checks
#print axioms JsProof.Test262.SmStrictGet.result
#print axioms JsProof.Test262.SmStrictGet.getter
#print axioms JsProof.Test262.SmStrictGet.setProto
#print axioms JsProof.Test262.SmStrictGet.parse
#print axioms JsProof.Test262.SmStrictGet.fn
#print axioms JsProof.Test262.SmStrictGet.descriptor
#print axioms JsProof.Test262.SmStrictGet.props
#print axioms JsProof.Test262.SmStrictGet.first
#print axioms JsProof.Test262.SmStrictGet.define
#print axioms JsProof.Test262.SmStrictGet.Defined
#print axioms JsProof.Test262.SmStrictGet.defined
#print axioms JsProof.Test262.SmStrictGet.setup
#print axioms JsProof.Test262.SmStrictGet.started
#print axioms JsProof.Test262.SmStrictGet.Mode
#print axioms JsProof.Test262.SmStrictGet.Proxy
#print axioms JsProof.Test262.SmStrictGet.target
#print axioms JsProof.Test262.SmStrictGet.handler
#print axioms JsProof.Test262.SmStrictGet.spawn
#print axioms JsProof.Test262.SmStrictGet.Proxy.ordinary
#print axioms JsProof.Test262.SmStrictGet.attach
#print axioms JsProof.Test262.SmStrictGet.Attached
#print axioms JsProof.Test262.SmStrictGet.attached
#print axioms JsProof.Test262.SmStrictGet.base
#print axioms JsProof.Test262.SmStrictGet.HasBase
#print axioms JsProof.Test262.SmStrictGet.based
#print axioms JsProof.Test262.SmStrictGet.agrees
#print axioms JsProof.Test262.SmStrictGet.Twice
#print axioms JsProof.Test262.SmStrictGet.twice
#print axioms JsProof.Test262.SmStrictGet.accessor
#print axioms JsProof.Test262.SmStrictGet.strict
#print axioms JsProof.Test262.SmStrictGet.localRead
#print axioms JsProof.Test262.SmStrictGet.Local
#print axioms JsProof.Test262.SmStrictGet.local_get
#print axioms JsProof.Test262.SmStrictGet.chain
#print axioms JsProof.Test262.SmStrictGet.Reaches
#print axioms JsProof.Test262.SmStrictGet.reached
#print axioms JsProof.Test262.SmStrictGet.Proxy.lookup
#print axioms JsProof.Test262.SmStrictGet.trap
#print axioms JsProof.Test262.SmStrictGet.Proxy.queries
#print axioms JsProof.Test262.SmStrictGet.method
#print axioms JsProof.Test262.SmStrictGet.looked
#print axioms JsProof.Test262.SmStrictGet.intercepted
#print axioms JsProof.Test262.SmStrictGet.Dispatch
#print axioms JsProof.Test262.SmStrictGet.live
#print axioms JsProof.Test262.SmStrictGet.target_base
#print axioms JsProof.Test262.SmStrictGet.traps
#print axioms JsProof.Test262.SmStrictGet.through
#print axioms JsProof.Test262.SmStrictGet.Relay
#print axioms JsProof.Test262.SmStrictGet.forwards
#print axioms JsProof.Test262.SmStrictGet.perform
#print axioms JsProof.Test262.SmStrictGet.Sequence
#print axioms JsProof.Test262.SmStrictGet.sequence
#print axioms JsProof.Test262.SmStrictGet.approved
#print axioms JsProof.Test262.SmStrictGet.Runs
#print axioms JsProof.Test262.SmStrictGet.approved_iff
#print axioms JsProof.Test262.SmStrictGet.Runs.each
#print axioms JsProof.Test262.SmStrictGet.Pass
#print axioms JsProof.Test262.SmStrictGet.verified
#print axioms JsProof.Test262.SmStrictGet.Pass.replay
