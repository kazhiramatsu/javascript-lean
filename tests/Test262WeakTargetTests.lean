import Test262WeakTarget
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.WeakTarget.updated
#print axioms JsProof.Test262.WeakTarget.attached
#print axioms JsProof.Test262.WeakTarget.defined
#print axioms JsProof.Test262.WeakTarget.targeted
#print axioms JsProof.Test262.WeakTarget.prepared
#print axioms JsProof.Test262.WeakTarget.callback_error
#print axioms JsProof.Test262.WeakTarget.read_error
#print axioms JsProof.Test262.WeakTarget.failure_origin
#print axioms JsProof.Test262.WeakTarget.first_count
#print axioms JsProof.Test262.WeakTarget.once
#print axioms JsProof.Test262.WeakTarget.non_object
#print axioms JsProof.Test262.WeakTarget.custom
#print axioms JsProof.Test262.WeakTarget.created
#print axioms JsProof.Test262.WeakTarget.caught
#print axioms JsProof.Test262.WeakTarget.inspected
#print axioms JsProof.Test262.WeakTarget.observed
#print axioms JsProof.Test262.WeakTarget.planned
#print axioms JsProof.Test262.WeakTarget.compiled
#print axioms JsProof.Test262.WeakTarget.check
#print axioms JsProof.Test262.WeakTarget.passBoth
#print axioms JsProof.Test262.WeakTarget.lexAll
#print axioms JsProof.Test262.WeakTarget.parse
#print axioms JsProof.Test262.WeakTarget.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem control_primitives : accepted "var m;function make(){}make.prototype=32;m=Reflect.construct(WeakRef,[{}],make);assert.sameValue(Object.getPrototypeOf(m),WeakRef.prototype);make.prototype=null;m=Reflect.construct(WeakRef,[{}],make);assert.sameValue(Object.getPrototypeOf(m),WeakRef.prototype);" = true :=
  by kernel_rfl

theorem control_symbol : accepted "var m;function make(){}function cb(){}make.prototype=Symbol();m=Reflect.construct(FinalizationRegistry,[cb],make);assert.sameValue(Object.getPrototypeOf(m),FinalizationRegistry.prototype);" = true :=
  by kernel_rfl

theorem control_abrupt : accepted "var count=0;var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){count+=1;throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(WeakRef,[{}],factory);});assert.sameValue(count,1);" = true :=
  by kernel_rfl

theorem control_bound : accepted "var w;w=Reflect.construct(WeakRef,[{}],Object);assert.sameValue(Object.getPrototypeOf(w),Object.prototype);var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){return Array.prototype;}});w=Reflect.construct(WeakRef,[{}],factory);assert.sameValue(Object.getPrototypeOf(w),Array.prototype);" = true :=
  by kernel_rfl

theorem control_ordinary : accepted "var m;function make(){}make.prototype=[];m=Reflect.construct(WeakRef,[{}],make);assert.sameValue(Object.getPrototypeOf(m),Array.prototype);" = false :=
  by kernel_rfl

theorem control_wrong_brand : accepted "var m;function make(){}make.prototype=32;m=Reflect.construct(WeakRef,[{}],make);assert.sameValue(Object.getPrototypeOf(m),FinalizationRegistry.prototype);make.prototype=null;m=Reflect.construct(WeakRef,[{}],make);assert.sameValue(Object.getPrototypeOf(m),WeakRef.prototype);" = false :=
  by kernel_rfl

theorem control_wrong_default : accepted "var m;function make(){}function cb(){}make.prototype=Symbol();m=Reflect.construct(FinalizationRegistry,[cb],make);assert.sameValue(Object.getPrototypeOf(m),Object.prototype);" = false :=
  by kernel_rfl

theorem control_missed_increment : accepted "var count=0;var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){count+=1;throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(WeakRef,[{}],factory);});assert.sameValue(count,0);" = false :=
  by kernel_rfl

theorem control_type_error_origin : accepted "var count=0;var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){count+=1;throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(WeakRef,[7],factory);});assert.sameValue(count,1);" = false :=
  by kernel_rfl

theorem control_wrong_type : accepted "var count=0;var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){count+=1;throw new Test262Error();}});assert.throws(TypeError,function(){Reflect.construct(WeakRef,[{}],factory);});assert.sameValue(count,1);" = false :=
  by kernel_rfl

theorem control_not_throw : accepted "var count=0;var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){return Array.prototype;}});assert.throws(Test262Error,function(){Reflect.construct(WeakRef,[{}],factory);});assert.sameValue(count,1);" = false :=
  by kernel_rfl

theorem control_line_break : accepted "var count=0;var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){count+=1;throw\nnew Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(WeakRef,[{}],factory);});assert.sameValue(count,1);" = false :=
  by kernel_rfl

theorem control_early_return : accepted "var w;w=Reflect.construct(WeakRef,[{}],Object);assert.sameValue(Object.getPrototypeOf(w),Object.prototype);var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){return/*\n*/Array.prototype;}});w=Reflect.construct(WeakRef,[{}],factory);assert.sameValue(Object.getPrototypeOf(w),Array.prototype);" = false :=
  by kernel_rfl

theorem control_wrong_variable : accepted "var w;w=Reflect.construct(WeakRef,[{}],Object);assert.sameValue(Object.getPrototypeOf(w),Object.prototype);var factory=function(){}.bind(null);Object.defineProperty(factory,'prototype',{get:function(){return Array.prototype;}});w=Reflect.construct(WeakRef,[{}],factory);assert.sameValue(Object.getPrototypeOf(m),Array.prototype);" = false :=
  by kernel_rfl

theorem control_bad_declaration : accepted "var m;function make(){}make.prototype=Symbol();m=Reflect.construct(FinalizationRegistry,[cb],make);assert.sameValue(Object.getPrototypeOf(m),FinalizationRegistry.prototype);" = false :=
  by kernel_rfl

theorem control_unread : accepted "var m;function make(){}function cb(){}make.prototype=Symbol();m=Reflect.construct(FinalizationRegistry,[cb],make);assert.sameValue(Object.getPrototypeOf(m),FinalizationRegistry.prototype);extra();" = false :=
  by kernel_rfl
end JsProof.Test262.WeakTarget
