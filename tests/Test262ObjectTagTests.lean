import Test262ObjectTagFacts
import Test262Reflexivity

/-!
Small source-level controls for projected tag observations and rejection
of unmodeled reads or restricted grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Tagging.run
#print axioms JsProof.Objects.Tagging.builtin
#print axioms JsProof.Objects.Tagging.render
#print axioms JsProof.Objects.Tagging.coerced
#print axioms JsProof.Objects.Tagging.sound
#print axioms JsProof.Objects.Tagging.complete
#print axioms JsProof.Objects.Tagging.run_iff
#print axioms JsProof.Objects.Tagging.deterministic
#print axioms JsProof.Objects.Tagging.read_iff
#print axioms JsProof.Objects.Tagging.after_trap
#print axioms JsProof.Objects.Tagging.before_get
#print axioms JsProof.Objects.Tagging.observed
#print axioms JsProof.Objects.Tagging.getter_exception
#print axioms JsProof.Objects.Tagging.override_tag
#print axioms JsProof.Objects.Tagging.fallback
#print axioms JsProof.Objects.Tagging.original_class
#print axioms JsProof.Objects.Tagging.array_before_revocation
#print axioms JsProof.Objects.Tagging.no_tag
#print axioms JsProof.Objects.Tagging.enough
#print axioms JsProof.Objects.Tagging.replay
#print axioms JsProof.Objects.Tagging.checked_iff
#print axioms JsProof.Test262.ObjectTag.lexAll
#print axioms JsProof.Test262.ObjectTag.parse
#print axioms JsProof.Test262.ObjectTag.evaluate
#print axioms JsProof.Test262.ObjectTag.ops
#print axioms JsProof.Test262.ObjectTag.Program.run
#print axioms JsProof.Test262.ObjectTag.Program.check
#print axioms JsProof.Test262.ObjectTag.lexical_read
#print axioms JsProof.Test262.ObjectTag.uninitialized
#print axioms JsProof.Test262.ObjectTag.global
#print axioms JsProof.Test262.ObjectTag.call_iff
#print axioms JsProof.Test262.ObjectTag.term_iff
#print axioms JsProof.Test262.ObjectTag.invoked_unique
#print axioms JsProof.Test262.ObjectTag.tag_read
#print axioms JsProof.Test262.ObjectTag.normal_tag
#print axioms JsProof.Test262.ObjectTag.matches_iff
#print axioms JsProof.Test262.ObjectTag.unsupported_error
#print axioms JsProof.Test262.ObjectTag.phase_iff
#print axioms JsProof.Test262.ObjectTag.step_iff
#print axioms JsProof.Test262.ObjectTag.process_iff
#print axioms JsProof.Test262.ObjectTag.prepare_iff
#print axioms JsProof.Test262.ObjectTag.execute_iff
#print axioms JsProof.Test262.ObjectTag.run_iff
#print axioms JsProof.Test262.ObjectTag.Ran.unique
#print axioms JsProof.Test262.ObjectTag.Ran.focus
#print axioms JsProof.Test262.ObjectTag.check_iff
#print axioms JsProof.Test262.ObjectTag.pass
#print axioms JsProof.Test262.ObjectTag.Pass.calls
#print axioms JsProof.Test262.ObjectTag.defined
#print axioms JsProof.Test262.ObjectTag.removed
#print axioms JsProof.Test262.ObjectTag.iterator_fallback
#print axioms JsProof.Test262.ObjectTag.revoked
#print axioms JsProof.Test262.ObjectTag.revoke_silent
#print axioms JsProof.Test262.ObjectTag.method_descriptor
#print axioms JsProof.Test262.ObjectTag.symbol_tag

namespace Tests

def accepts (src : String) : Bool :=
  match lexAll src with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

example : accepts "var v=function*(){};var p=new Proxy(v,{});delete p.constructor.prototype[Symbol.toStringTag];assert.sameValue(Object.prototype.toString.call(p),'[object Function]');" = true := by kernel_rfl
example : accepts "var tag=Object.prototype.toString;var r=/./;Object.defineProperty(r,Symbol.toStringTag,{get:function(){return new String('custom')}});assert.sameValue(tag.call(r),'[object RegExp]');" = true := by kernel_rfl
example : accepts "var x={};x[Symbol.toStringTag]='\\ud800';assert.sameValue(x.toString(),'[object \\ud800]');" = true := by kernel_rfl
example : accepts "var x=Object.defineProperty({},Symbol.toStringTag,{get:function(){throw new Test262Error()}});assert.throws(Test262Error,function(){x.toString()});" = true := by kernel_rfl
example : accepts "let x=x;assert.sameValue(Object.prototype.toString.call(x),'[object Undefined]');" = false := by kernel_rfl
example : accepts "var p=Proxy.revocable([],{});p.revoke();assert.sameValue(Object.prototype.toString.call(p.proxy),'[object Array]');" = false := by kernel_rfl
example : accepts "var x={toString:function(){return 'other'}};assert.sameValue(x.toString(),'[object Object]');" = false := by kernel_rfl
example : accepts "assert.sameValue(Object.prototype.toString.call(async/*\n*/function(){}),'[object AsyncFunction]');" = false := by kernel_rfl
example : accepts "assert.sameValue(Object.prototype.toString.call(/./g),'[object RegExp]');" = false := by kernel_rfl

example : accepts "delete () => {}[Symbol.toStringTag];assert.sameValue({}.toString(),'[object Object]');" = false := by kernel_rfl

end Tests
end JsProof.Test262.ObjectTag
