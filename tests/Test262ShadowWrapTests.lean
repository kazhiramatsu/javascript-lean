import Test262ShadowWrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowWrap.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : normal .deleteLength ⟨.length,ShadowBase.num 0⟩ = true := by kernel_rfl
example : normal (.plain true) ⟨.name,ShadowBase.str "fn"⟩ = true := by kernel_rfl
example : normal (.getter .length (some (.primitive (.number (.ofInt (-1)))))) ⟨.length,ShadowBase.num 0⟩ = true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`const fn=()=>{};Object.defineProperty(fn,'length',{get(){throw new Error('test');},});fn;`),'caught');" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`const fn=()=>{};Object.defineProperty(fn,'length',{get(){throw\nnew Error('test');},});fn;`),'caught');" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`const revocable=Proxy.revocable(()=>{},{}); revocable.revoke();revocable.proxy;`),'caught');" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const fn=r.evaluate(`globalThis.revocable=Proxy.revocable(()=>{},{});globalThis.revocable.proxy;`);r.evaluate(`revocable.revoke()`);assert.throws(TypeError,()=>fn());" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const fn=r.evaluate(`globalThis.revocable=Proxy.revocable(()=>{},{});globalThis.revocable.proxy;`);r.evaluate(`other.revoke()`);assert.throws(TypeError,()=>fn());" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();let wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'length',{get:()=>Infinity,enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'length',{value:Infinity,enumerable:false,writable:false,configurable:true,});" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();let wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'length',{get:()=>Infinity,enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'length',{value:Infinity,enumerable:false,writable:false,configurable:true,});" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();let wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'length',{get:()=>-Infinity,enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'length',{value:2,enumerable:false,writable:false,configurable:true,});" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();let wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'name',{get:()=>'bright',enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'name',{value:'bright',enumerable:false,writable:false,configurable:true,});for(const name of [null,undefined,0,'1n',false,NaN,Infinity,'Symbol()','[]','{}']){wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'name',{value: ${String(name)},enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'name',{value:'',enumerable:false,writable:false,configurable:true,});}" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();let wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'name',{get:()=>'bright',enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'name',{value:'bright',enumerable:false,writable:false,configurable:true,});for(const name of [null,undefined,0,'1n',false,NaN,Infinity,'Symbol()','[]','{}']){wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'name',{value: ${String(fn)},enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'name',{value:'',enumerable:false,writable:false,configurable:true,});}" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();let wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'name',{get:()=>'bright',enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'name',{value:'bright',enumerable:false,writable:false,configurable:true,});for(const name of [null,undefined,0,'1n',false,NaN,Infinity,'Symbol()','[]','{}']){wrapped=r.evaluate(`function fn(){}Object.defineProperty(fn,'name',{value: //${String(name)},enumerable:false,configurable:true,});fn;`);verifyProperty(wrapped,'name',{value:'',enumerable:false,writable:false,configurable:true,});}" = none := by kernel_rfl

end JsProof.Test262.ShadowWrap.Tests

#print axioms JsProof.Test262.ShadowWrap.title
#print axioms JsProof.Test262.ShadowWrap.unnamed
#print axioms JsProof.Test262.ShadowWrap.shell
#print axioms JsProof.Test262.ShadowWrap.inspect
#print axioms JsProof.Test262.ShadowWrap.readLength
#print axioms JsProof.Test262.ShadowWrap.complete
#print axioms JsProof.Test262.ShadowWrap.copy
#print axioms JsProof.Test262.ShadowWrap.boundary
#print axioms JsProof.Test262.ShadowWrap.wrap
#print axioms JsProof.Test262.ShadowWrap.Inspected
#print axioms JsProof.Test262.ShadowWrap.Copied
#print axioms JsProof.Test262.ShadowWrap.length_iff
#print axioms JsProof.Test262.ShadowWrap.copy_iff
#print axioms JsProof.Test262.ShadowWrap.wrap_iff
#print axioms JsProof.Test262.ShadowWrap.failed_own
#print axioms JsProof.Test262.ShadowWrap.thrown_length
#print axioms JsProof.Test262.ShadowWrap.thrown_name
#print axioms JsProof.Test262.ShadowWrap.copied
#print axioms JsProof.Test262.ShadowWrap.Field
#print axioms JsProof.Test262.ShadowWrap.Field.key
#print axioms JsProof.Test262.ShadowWrap.Material
#print axioms JsProof.Test262.ShadowWrap.Material.spell
#print axioms JsProof.Test262.ShadowWrap.Material.realize
#print axioms JsProof.Test262.ShadowWrap.materials
#print axioms JsProof.Test262.ShadowWrap.not_text
#print axioms JsProof.Test262.ShadowWrap.no_conversion
#print axioms JsProof.Test262.ShadowWrap.Edit
#print axioms JsProof.Test262.ShadowWrap.Event
#print axioms JsProof.Test262.ShadowWrap.Store
#print axioms JsProof.Test262.ShadowWrap.target
#print axioms JsProof.Test262.ShadowWrap.getter
#print axioms JsProof.Test262.ShadowWrap.proto
#print axioms JsProof.Test262.ShadowWrap.initial
#print axioms JsProof.Test262.ShadowWrap.getterDesc
#print axioms JsProof.Test262.ShadowWrap.dataDesc
#print axioms JsProof.Test262.ShadowWrap.alter
#print axioms JsProof.Test262.ShadowWrap.build
#print axioms JsProof.Test262.ShadowWrap.Built
#print axioms JsProof.Test262.ShadowWrap.alter_iff
#print axioms JsProof.Test262.ShadowWrap.build_iff
#print axioms JsProof.Test262.ShadowWrap.read
#print axioms JsProof.Test262.ShadowWrap.execute
#print axioms JsProof.Test262.ShadowWrap.Executed
#print axioms JsProof.Test262.ShadowWrap.execute_iff
#print axioms JsProof.Test262.ShadowWrap.Proxy.Store
#print axioms JsProof.Test262.ShadowWrap.Proxy.base
#print axioms JsProof.Test262.ShadowWrap.Proxy.outer
#print axioms JsProof.Test262.ShadowWrap.Proxy.start
#print axioms JsProof.Test262.ShadowWrap.Proxy.methodKey
#print axioms JsProof.Test262.ShadowWrap.Proxy.lookup
#print axioms JsProof.Test262.ShadowWrap.Proxy.deny
#print axioms JsProof.Test262.ShadowWrap.Proxy.hooks
#print axioms JsProof.Test262.ShadowWrap.Proxy.cross
#print axioms JsProof.Test262.ShadowWrap.Proxy.late
#print axioms JsProof.Test262.ShadowWrap.Proxy.wrapperId
#print axioms JsProof.Test262.ShadowWrap.Proxy.dead
#print axioms JsProof.Test262.ShadowWrap.Proxy.hidden
#print axioms JsProof.Test262.ShadowWrap.Proxy.lifecycle
#print axioms JsProof.Test262.ShadowWrap.Proxy.before
#print axioms JsProof.Test262.ShadowWrap.Proxy.after
#print axioms JsProof.Test262.ShadowWrap.Proxy.trapName
#print axioms JsProof.Test262.ShadowWrap.Proxy.installed
#print axioms JsProof.Test262.ShadowWrap.Proxy.phase
#print axioms JsProof.Test262.ShadowWrap.Proxy.raised
#print axioms JsProof.Test262.ShadowWrap.Proxy.descriptor_trap
#print axioms JsProof.Test262.ShadowWrap.trial
#print axioms JsProof.Test262.ShadowWrap.Request
#print axioms JsProof.Test262.ShadowWrap.wantEvents
#print axioms JsProof.Test262.ShadowWrap.probe
#print axioms JsProof.Test262.ShadowWrap.Probed
#print axioms JsProof.Test262.ShadowWrap.probe_iff
#print axioms JsProof.Test262.ShadowWrap.Claim
#print axioms JsProof.Test262.ShadowWrap.Claim.helper
#print axioms JsProof.Test262.ShadowWrap.normal
#print axioms JsProof.Test262.ShadowWrap.Normal
#print axioms JsProof.Test262.ShadowWrap.normal_iff
#print axioms JsProof.Test262.ShadowWrap.Thrown
#print axioms JsProof.Test262.ShadowWrap.emitted
#print axioms JsProof.Test262.ShadowWrap.Claim.ok
#print axioms JsProof.Test262.ShadowWrap.Claim.Evidence
#print axioms JsProof.Test262.ShadowWrap.evidence_iff
#print axioms JsProof.Test262.ShadowWrap.Program
#print axioms JsProof.Test262.ShadowWrap.approved
#print axioms JsProof.Test262.ShadowWrap.Sequence
#print axioms JsProof.Test262.ShadowWrap.sequence_iff
#print axioms JsProof.Test262.ShadowWrap.Observed
#print axioms JsProof.Test262.ShadowWrap.approved_iff
#print axioms JsProof.Test262.ShadowWrap.lex
#print axioms JsProof.Test262.ShadowWrap.abbreviated_getter
#print axioms JsProof.Test262.ShadowWrap.readKey
#print axioms JsProof.Test262.ShadowWrap.readValue
#print axioms JsProof.Test262.ShadowWrap.zeroArrow
#print axioms JsProof.Test262.ShadowWrap.throwBody
#print axioms JsProof.Test262.ShadowWrap.descriptor
#print axioms JsProof.Test262.ShadowWrap.attributes
#print axioms JsProof.Test262.ShadowWrap.done
#print axioms JsProof.Test262.ShadowWrap.fullGetter
#print axioms JsProof.Test262.ShadowWrap.thrownMethod
#print axioms JsProof.Test262.ShadowWrap.decl
#print axioms JsProof.Test262.ShadowWrap.readTarget
#print axioms JsProof.Test262.ShadowWrap.revocable
#print axioms JsProof.Test262.ShadowWrap.denial
#print axioms JsProof.Test262.ShadowWrap.outerValue
#print axioms JsProof.Test262.ShadowWrap.stringified
#print axioms JsProof.Test262.ShadowWrap.inserted
#print axioms JsProof.Test262.ShadowWrap.splice
#print axioms JsProof.Test262.ShadowWrap.entries
#print axioms JsProof.Test262.ShadowWrap.loopHeader
#print axioms JsProof.Test262.ShadowWrap.layout
#print axioms JsProof.Test262.ShadowWrap.request
#print axioms JsProof.Test262.ShadowWrap.fill
#print axioms JsProof.Test262.ShadowWrap.fill_exact
#print axioms JsProof.Test262.ShadowWrap.series
#print axioms JsProof.Test262.ShadowWrap.evaluation
#print axioms JsProof.Test262.ShadowWrap.after
#print axioms JsProof.Test262.ShadowWrap.exceptions
#print axioms JsProof.Test262.ShadowWrap.assignments
#print axioms JsProof.Test262.ShadowWrap.rows
#print axioms JsProof.Test262.ShadowWrap.parse
#print axioms JsProof.Test262.ShadowWrap.Pass
#print axioms JsProof.Test262.ShadowWrap.verified
#print axioms JsProof.Test262.ShadowWrap.Pass.replay
