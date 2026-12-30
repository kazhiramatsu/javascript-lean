import Test262SmSuperProxy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperProxy.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def sample : Program := ⟨"root","alt",7,.transcribed,13,"plain","auto"⟩
example : invoke sample .construct = some (.normal (.object 14),fallback sample) :=
  (actual_constructor _).2.1
example : read 0 (explicit sample) 17 = some (.typeError,explicit sample) :=
  (first_live sample).selected _
example : attempt 42 .implicit (implicit sample) 21 = some (.typeError,implicit sample) :=
  (second_live sample).failure _ _
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = some true := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.construct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = some false := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.costruct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = none := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return\n13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = none := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,x){if(x==='prototype')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = none := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,r){if(x==='length')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = none := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return 13;return Reflect.get(a,x,a);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = none := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = none := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(TypeError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());" = none := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nroot.prototype=7;\nassert.throws(TypeError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = none := by kernel_rfl
example : inspect "class root{constructor(){}}\nfunction alt(){}\nalt.prototype=7;\nassert.throws(ReferenceError,()=>Reflect.consruct(root,[],alt));\nfunction get(a,x,r){if(x==='prototype')return 13;return Reflect.get(a,x,r);}\nclass plain extends root{constructor(){super();}}\nassert.throws(TypeError,()=>new new Proxy(plain,{get})());\nclass auto extends root{}\nassert.throws(TypeError,()=>new new Proxy(auto,{get})());" = none := by kernel_rfl

end JsProof.Test262.SmSuperProxy.Tests

#print axioms JsProof.Test262.SmSuperProxy.lex
#print axioms JsProof.Test262.SmSuperProxy.scheme
#print axioms JsProof.Test262.SmSuperProxy.piece
#print axioms JsProof.Test262.SmSuperProxy.Method
#print axioms JsProof.Test262.SmSuperProxy.Method.spelling
#print axioms JsProof.Test262.SmSuperProxy.Program
#print axioms JsProof.Test262.SmSuperProxy.fresh
#print axioms JsProof.Test262.SmSuperProxy.id
#print axioms JsProof.Test262.SmSuperProxy.parent
#print axioms JsProof.Test262.SmSuperProxy.negative
#print axioms JsProof.Test262.SmSuperProxy.first
#print axioms JsProof.Test262.SmSuperProxy.hook
#print axioms JsProof.Test262.SmSuperProxy.branch
#print axioms JsProof.Test262.SmSuperProxy.parse
#print axioms JsProof.Test262.SmSuperProxy.reflection
#print axioms JsProof.Test262.SmSuperProxy.roots
#print axioms JsProof.Test262.SmSuperProxy.declarations
#print axioms JsProof.Test262.SmSuperProxy.start
#print axioms JsProof.Test262.SmSuperProxy.assigned
#print axioms JsProof.Test262.SmSuperProxy.withArgs
#print axioms JsProof.Test262.SmSuperProxy.write
#print axioms JsProof.Test262.SmSuperProxy.missing
#print axioms JsProof.Test262.SmSuperProxy.present
#print axioms JsProof.Test262.SmSuperProxy.array
#print axioms JsProof.Test262.SmSuperProxy.dispatch
#print axioms JsProof.Test262.SmSuperProxy.invoke
#print axioms JsProof.Test262.SmSuperProxy.miss_call
#print axioms JsProof.Test262.SmSuperProxy.fallback
#print axioms JsProof.Test262.SmSuperProxy.replacement
#print axioms JsProof.Test262.SmSuperProxy.actual_constructor
#print axioms JsProof.Test262.SmSuperProxy.handler
#print axioms JsProof.Test262.SmSuperProxy.wrap
#print axioms JsProof.Test262.SmSuperProxy.explicit
#print axioms JsProof.Test262.SmSuperProxy.implicit
#print axioms JsProof.Test262.SmSuperProxy.links
#print axioms JsProof.Test262.SmSuperProxy.eligible
#print axioms JsProof.Test262.SmSuperProxy.method
#print axioms JsProof.Test262.SmSuperProxy.trap
#print axioms JsProof.Test262.SmSuperProxy.query
#print axioms JsProof.Test262.SmSuperProxy.read
#print axioms JsProof.Test262.SmSuperProxy.actual_trap
#print axioms JsProof.Test262.SmSuperProxy.mismatch
#print axioms JsProof.Test262.SmSuperProxy.Live
#print axioms JsProof.Test262.SmSuperProxy.Live.selected
#print axioms JsProof.Test262.SmSuperProxy.Live.absent
#print axioms JsProof.Test262.SmSuperProxy.wrap_shape
#print axioms JsProof.Test262.SmSuperProxy.wrapped
#print axioms JsProof.Test262.SmSuperProxy.first_live
#print axioms JsProof.Test262.SmSuperProxy.second_live
#print axioms JsProof.Test262.SmSuperProxy.allocate
#print axioms JsProof.Test262.SmSuperProxy.Why
#print axioms JsProof.Test262.SmSuperProxy.parentOf
#print axioms JsProof.Test262.SmSuperProxy.ops
#print axioms JsProof.Test262.SmSuperProxy.build
#print axioms JsProof.Test262.SmSuperProxy.machine
#print axioms JsProof.Test262.SmSuperProxy.attempt
#print axioms JsProof.Test262.SmSuperProxy.Live.parent
#print axioms JsProof.Test262.SmSuperProxy.Live.blocked
#print axioms JsProof.Test262.SmSuperProxy.Live.stop
#print axioms JsProof.Test262.SmSuperProxy.Live.no_receiver
#print axioms JsProof.Test262.SmSuperProxy.Live.forwarded
#print axioms JsProof.Test262.SmSuperProxy.Live.failure
#print axioms JsProof.Test262.SmSuperProxy.e0
#print axioms JsProof.Test262.SmSuperProxy.e1
#print axioms JsProof.Test262.SmSuperProxy.e2
#print axioms JsProof.Test262.SmSuperProxy.e3
#print axioms JsProof.Test262.SmSuperProxy.approved
#print axioms JsProof.Test262.SmSuperProxy.Runs
#print axioms JsProof.Test262.SmSuperProxy.base
#print axioms JsProof.Test262.SmSuperProxy.wrong_name
#print axioms JsProof.Test262.SmSuperProxy.approved_iff
#print axioms JsProof.Test262.SmSuperProxy.Runs.distinct
#print axioms JsProof.Test262.SmSuperProxy.Pass
#print axioms JsProof.Test262.SmSuperProxy.verified
#print axioms JsProof.Test262.SmSuperProxy.Pass.replay
