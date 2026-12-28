import Test262WeakLife
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Weak.permitted_iff
#print axioms JsProof.Objects.Weak.self_forbidden
#print axioms JsProof.Objects.Weak.optional_token
#print axioms JsProof.Objects.Weak.same_token
#print axioms JsProof.Objects.Weak.prune_found
#print axioms JsProof.Objects.Weak.prune_retained
#print axioms JsProof.Objects.Weak.prune_twice
#print axioms JsProof.Objects.Weak.visible_clear
#print axioms JsProof.Objects.Weak.visible_prune
#print axioms JsProof.Objects.Weak.prune_after_sweep
#print axioms JsProof.Objects.Weak.linked_initial
#print axioms JsProof.Objects.Weak.put_here
#print axioms JsProof.Objects.Weak.put_other
#print axioms JsProof.Objects.Weak.Link.write
#print axioms JsProof.Objects.Weak.Link.keep
#print axioms JsProof.Objects.Weak.Link.sweep
#print axioms JsProof.Objects.Weak.Link.collections
#print axioms JsProof.Objects.Weak.collected_kept
#print axioms JsProof.Objects.Weak.unkept
#print axioms JsProof.Objects.Weak.after_construction
#print axioms JsProof.Objects.Weak.after_deref
#print axioms JsProof.Objects.Weak.after_clear
#print axioms JsProof.Objects.Weak.invalid_this
#print axioms JsProof.Objects.Weak.registered_iff
#print axioms JsProof.Objects.Weak.removed_iff
#print axioms JsProof.Objects.Weak.register_link
#print axioms JsProof.Objects.Weak.unregister_link
#print axioms JsProof.Objects.Weak.dispatch_link
#print axioms JsProof.Objects.Weak.simulate
#print axioms JsProof.Objects.Weak.simulate_after
#print axioms JsProof.Objects.Weak.replay_exists
#print axioms JsProof.Objects.Weak.replies_stable
#print axioms JsProof.Objects.Weak.check_iff
#print axioms JsProof.Objects.Weak.guaranteed_iff
#print axioms JsProof.Objects.Weak.removed_first
#print axioms JsProof.Objects.Weak.no_choice
#print axioms JsProof.Objects.Weak.empty_registry
#print axioms JsProof.Objects.Weak.later_deref
#print axioms JsProof.Test262.WeakLife.identified
#print axioms JsProof.Test262.WeakLife.prototypes
#print axioms JsProof.Test262.WeakLife.methods
#print axioms JsProof.Test262.WeakLife.evaluated
#print axioms JsProof.Test262.WeakLife.known_output
#print axioms JsProof.Test262.WeakLife.installed
#print axioms JsProof.Test262.WeakLife.allocated
#print axioms JsProof.Test262.WeakLife.initialized
#print axioms JsProof.Test262.WeakLife.invalid_arg
#print axioms JsProof.Test262.WeakLife.no_new
#print axioms JsProof.Test262.WeakLife.registry_born
#print axioms JsProof.Test262.WeakLife.known
#print axioms JsProof.Test262.WeakLife.resolved
#print axioms JsProof.Test262.WeakLife.invoked
#print axioms JsProof.Test262.WeakLife.invoke_unbound
#print axioms JsProof.Test262.WeakLife.interpreted
#print axioms JsProof.Test262.WeakLife.same_true
#print axioms JsProof.Test262.WeakLife.same_false
#print axioms JsProof.Test262.WeakLife.planned
#print axioms JsProof.Test262.WeakLife.compiled
#print axioms JsProof.Test262.WeakLife.check
#print axioms JsProof.Test262.WeakLife.stable
#print axioms JsProof.Test262.WeakLife.passBoth
#print axioms JsProof.Test262.WeakLife.lexAll
#print axioms JsProof.Test262.WeakLife.parse
#print axioms JsProof.Test262.WeakLife.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem control_reference : accepted "var a={};var weak=new WeakRef(a);assert.sameValue(weak.deref(),a);" = true :=
  by kernel_rfl

theorem control_detached : accepted "var a={};var weak=new WeakRef(a);var f=WeakRef.prototype.deref;assert.sameValue(f.call(weak),a);" = true :=
  by kernel_rfl

theorem control_decoy : accepted "var f=WeakRef.prototype.deref;assert.throws(TypeError,function(){f.call({['[[Target]]']:{}});});" = true :=
  by kernel_rfl

theorem control_prototype : accepted "var a={};var weak=new WeakRef(a);assert.sameValue(Object.getPrototypeOf(weak),WeakRef.prototype);assert.sameValue(Object.isExtensible(weak),true);" = true :=
  by kernel_rfl

theorem control_symbols : accepted "var w=new WeakRef(Symbol.iterator);assert.sameValue(w.deref(),Symbol.iterator);w=new WeakRef(Symbol('q'));assert.notSameValue(w.deref(),Symbol('q'));" = true :=
  by kernel_rfl

theorem control_bad_registered : accepted "var k=Symbol.for('s');assert.throws(TypeError,()=>new WeakRef(k));" = true :=
  by kernel_rfl

theorem control_undefined_input : accepted "assert.throws(TypeError,()=>new WeakRef());" = true :=
  by kernel_rfl

theorem control_ordinary_call : accepted "assert.throws(TypeError,()=>FinalizationRegistry(function(){}));" = true :=
  by kernel_rfl

theorem control_not_callable : accepted "assert.throws(TypeError,()=>new FinalizationRegistry([]));" = true :=
  by kernel_rfl

theorem control_duplicate : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');r.register(a,3,s);r.register(s,3,s);assert.sameValue(r.unregister(s),true);assert.sameValue(r.unregister(s),false);" = true :=
  by kernel_rfl

theorem control_wrong_result : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');r.register(a,3,s);r.register(s,3,s);assert.sameValue(r.unregister(s),false);assert.sameValue(r.unregister(s),false);" = false :=
  by kernel_rfl

theorem control_held_value : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');r.register(s,a);assert.sameValue(r.unregister(a),false);" = true :=
  by kernel_rfl

theorem control_cyclic : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');assert.sameValue(r.register(r,a,r),undefined);" = true :=
  by kernel_rfl

theorem control_non_target : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');assert.throws(TypeError,()=>r.register(s,s));" = true :=
  by kernel_rfl

theorem control_bad_brand : accepted "var x=new WeakMap();var op=FinalizationRegistry.prototype.unregister;assert.throws(TypeError,()=>op.call(x,{}));" = true :=
  by kernel_rfl

theorem control_mutual : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');var d=FinalizationRegistry.prototype.register;assert.sameValue(d.call(r,a,undefined,s),undefined);assert.sameValue(r.unregister(s),true);" = true :=
  by kernel_rfl

theorem control_registered_token : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');assert.throws(TypeError,()=>r.register(a,undefined,Symbol.for('k')));" = true :=
  by kernel_rfl

theorem control_unknown : accepted "var a={};var weak=new WeakRef(a);assert.throws(TypeError,()=>wrong.deref());" = false :=
  by kernel_rfl

theorem control_missing_slots : accepted "var f=WeakRef.prototype.deref;assert.sameValue(f.call({['[[Target]]']:{}}),undefined);" = false :=
  by kernel_rfl

theorem control_wrong_alias : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');assert.throws(TypeError,()=>r.register(s,Symbol('k')));" = false :=
  by kernel_rfl

theorem control_no_gc : accepted "var a={};var weak=new WeakRef(a);assert.sameValue(weak.deref(),undefined);" = false :=
  by kernel_rfl

theorem control_bad_callback : accepted "var n=FinalizationRegistry();assert.sameValue(n,undefined);" = false :=
  by kernel_rfl

theorem control_hidden_result_binding : accepted "var a={};var weak=new WeakRef(a);var v=weak.deref();assert.sameValue(v,a);" = false :=
  by kernel_rfl

theorem control_arrow_newline : accepted "var r=new FinalizationRegistry(function(){});var a={};var s=Symbol('k');assert.throws(TypeError,()\n=>r.register(a,a));" = false :=
  by kernel_rfl

theorem control_reserved : accepted "var assert={};var a={};var weak=new WeakRef(a);assert.sameValue(weak.deref(),a);" = false :=
  by kernel_rfl

theorem control_unread : accepted "var a={};var weak=new WeakRef(a);assert.sameValue(weak.deref(),a);z;" = false :=
  by kernel_rfl
end JsProof.Test262.WeakLife
