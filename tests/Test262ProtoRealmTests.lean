import Test262ProtoRealmFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ProtoRealm.lexAll
#print axioms JsProof.Test262.ProtoRealm.parse
#print axioms JsProof.Test262.ProtoRealm.Actor.choose
#print axioms JsProof.Test262.ProtoRealm.Actor.update
#print axioms JsProof.Test262.ProtoRealm.Select
#print axioms JsProof.Test262.ProtoRealm.prepare
#print axioms JsProof.Test262.ProtoRealm.construct
#print axioms JsProof.Test262.ProtoRealm.World.bind
#print axioms JsProof.Test262.ProtoRealm.World.callee
#print axioms JsProof.Test262.ProtoRealm.World.expected
#print axioms JsProof.Test262.ProtoRealm.World.plan
#print axioms JsProof.Test262.ProtoRealm.Step
#print axioms JsProof.Test262.ProtoRealm.Ran
#print axioms JsProof.Test262.ProtoRealm.Program.run
#print axioms JsProof.Test262.ProtoRealm.Program.check
#print axioms JsProof.Test262.ProtoRealm.Pass
#print axioms JsProof.Test262.ProtoRealm.read_target
#print axioms JsProof.Test262.ProtoRealm.update_target
#print axioms JsProof.Test262.ProtoRealm.update_preserves_realm
#print axioms JsProof.Test262.ProtoRealm.target_exact
#print axioms JsProof.Test262.ProtoRealm.select_iff
#print axioms JsProof.Test262.ProtoRealm.selected_unique
#print axioms JsProof.Test262.ProtoRealm.fallback_all
#print axioms JsProof.Test262.ProtoRealm.foreign_separate
#print axioms JsProof.Test262.ProtoRealm.object_wins
#print axioms JsProof.Test262.ProtoRealm.constructed
#print axioms JsProof.Test262.ProtoRealm.non_object
#print axioms JsProof.Test262.ProtoRealm.array_invalid
#print axioms JsProof.Test262.ProtoRealm.array_ok
#print axioms JsProof.Test262.ProtoRealm.helper_array
#print axioms JsProof.Test262.ProtoRealm.bound_forwards
#print axioms JsProof.Test262.ProtoRealm.proxy_forwards
#print axioms JsProof.Test262.ProtoRealm.dynamic_prototypes
#print axioms JsProof.Test262.ProtoRealm.lookup_new
#print axioms JsProof.Test262.ProtoRealm.saved
#print axioms JsProof.Test262.ProtoRealm.bound
#print axioms JsProof.Test262.ProtoRealm.select_unique_call
#print axioms JsProof.Test262.ProtoRealm.plain_iff
#print axioms JsProof.Test262.ProtoRealm.guard_same
#print axioms JsProof.Test262.ProtoRealm.step_iff
#print axioms JsProof.Test262.ProtoRealm.execute_iff
#print axioms JsProof.Test262.ProtoRealm.Ran.unique
#print axioms JsProof.Test262.ProtoRealm.Step.count
#print axioms JsProof.Test262.ProtoRealm.Ran.count
#print axioms JsProof.Test262.ProtoRealm.check_iff
#print axioms JsProof.Test262.ProtoRealm.pass
#print axioms JsProof.Test262.ProtoRealm.Ready.fallback
#print axioms JsProof.Test262.ProtoRealm.ready_empty
#print axioms JsProof.Test262.ProtoRealm.ready_length
#print axioms JsProof.Test262.ProtoRealm.prepare_iff
#print axioms JsProof.Test262.ProtoRealm.ready_reflect
#print axioms JsProof.Test262.ProtoRealm.reflected
#print axioms JsProof.Test262.ProtoRealm.added_next
#print axioms JsProof.Test262.ProtoRealm.aux_next
#print axioms JsProof.Test262.ProtoRealm.Sequence.weaken
#print axioms JsProof.Test262.ProtoRealm.Sequence.append
#print axioms JsProof.Test262.ProtoRealm.Sequence.event
#print axioms JsProof.Test262.ProtoRealm.Sequence.distinct
#print axioms JsProof.Test262.ProtoRealm.Step.sequence
#print axioms JsProof.Test262.ProtoRealm.Ran.sequence
#print axioms JsProof.Test262.ProtoRealm.success_sequence

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Error,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Error.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Array,[4294967295],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Array.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Iterator,[1],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Iterator.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(WeakRef,[{}],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.WeakRef.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Promise,[function(){}],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Promise.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype={}; var obj=Reflect.construct(Date,[1970,0],C); assert.sameValue(Object.getPrototypeOf(obj),C.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=NaN; var D=function(){}.bind(); var obj=Reflect.construct(D,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Object.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); var r; C.prototype=-0;r=Reflect.construct(SyntaxError,[],C);assert.sameValue(Object.getPrototypeOf(r),ctx.SyntaxError.prototype); C.prototype=Symbol();r=Reflect.construct(TypeError,[],C);assert.sameValue(Object.getPrototypeOf(r),ctx.TypeError.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); var x=Array.of.call(C,1,4,6);assert.sameValue(Object.getPrototypeOf(x),C.prototype);" = true := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); var B=new ArrayBuffer(0); C.prototype=undefined; var obj=Reflect.construct(DataView,[B,0],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.DataView.prototype);" = true := by kernel_rfl
example : accepted "var r = $262.createRealm().global; var C = new r.Function(); var P = new Proxy(function(){},{}); var x=Reflect.construct(P,[],C); assert.sameValue(Object.getPrototypeOf(x),C.prototype);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(TypeError,[],C); assert.sameValue(Object.getPrototypeOf(obj),TypeError.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(URIError,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Error.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Object,[],C); assert.sameValue(Object.getPrototypeOf(obj),Object.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Array,[1],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Object.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype={}; var obj=Reflect.construct(Boolean,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Boolean.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var r=Array.from.call(C,[]);assert.sameValue(Object.getPrototypeOf(r),ctx.Array.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Error,[],C); assert.sameValue(Object.getPrototypeOf(obj),C.prototype);" = false := by kernel_rfl
example : accepted "var r = $262.createRealm().global; var C = new r.Function(); var P = new Proxy(function(){},{}); var x=Reflect.construct(P,[],C); assert.sameValue(Object.getPrototypeOf(x),r.Object.prototype);" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); let C; C.prototype=null; var obj=Reflect.construct(Error,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Error.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=--1; var obj=Reflect.construct(Error,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Error.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Date,[1970 0],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Date.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=01n; var obj=Reflect.construct(Object,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Object.prototype);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Array,[4294967296],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Array.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Iterator,[{}],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Iterator.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Promise,[{}],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Promise.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(FinalizationRegistry,[{}],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.FinalizationRegistry.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(DataView,[{}, 0],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.DataView.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(WeakRef,[0],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.WeakRef.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(GeneratorFunction,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.GeneratorFunction.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Map,[[]],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Map.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var m = $262.createRealm().global; var obj=Reflect.construct(Array,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Array.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); X.prototype=null; var obj=Reflect.construct(Map,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Map.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var c = Reflect.construct(Error,[],C); assert.sameValue(Object.getPrototypeOf(old),ctx.Error.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var name = Object.getPrototypeOf(ctx.eval('(0, function* () { throw 1; })')).constructor; var obj=Reflect.construct(Error,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Error.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var Error = Function; var obj=Reflect.construct(Error,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Error.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var t = Reflect.construct(Symbol, [], C); assert.sameValue(Object.getPrototypeOf(t),ctx.Symbol.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var tmp = Reflect.construct(Error,[],C);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Object,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Object.prototype);unmodeled();" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var A = new ctx.Function(); var obj=Reflect.construct(Object,[],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Object.prototype);" = false := by kernel_rfl
example : accepted "let ctx = $262.createRealm().global; let C = new ctx.Function(); C.prototype=null; var obj=Reflect.construct(Date,[1970,,0],C); assert.sameValue(Object.getPrototypeOf(obj),ctx.Date.prototype);" = false := by kernel_rfl
example : accepted "var r = $262.createRealm().global; var C = new r.Function(); var P = new Proxy(function(){},{construct(){return {};}}); var x=Reflect.construct(P,[],C); assert.sameValue(Object.getPrototypeOf(x),C.prototype);" = false := by kernel_rfl


end Tests
end JsProof.Test262.ProtoRealm
