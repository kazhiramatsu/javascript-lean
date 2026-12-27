import Test262YieldSpreadFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.YieldSpread.Lex.one
#print axioms JsProof.Test262.YieldSpread.lexAll
#print axioms JsProof.Test262.YieldSpread.parse
#print axioms JsProof.Test262.YieldSpread.Program.valid
#print axioms JsProof.Test262.YieldSpread.Program.prepare
#print axioms JsProof.Test262.YieldSpread.Program.run
#print axioms JsProof.Test262.YieldSpread.Program.check
#print axioms JsProof.Test262.YieldSpread.Pass
#print axioms JsProof.Test262.YieldSpread.Home.install
#print axioms JsProof.Test262.YieldSpread.Hidden.read
#print axioms JsProof.Test262.YieldSpread.Binding.select
#print axioms JsProof.Test262.YieldSpread.ArraySpread
#print axioms JsProof.Test262.YieldSpread.ObjectSpread
#print axioms JsProof.Test262.YieldSpread.resume
#print axioms JsProof.Test262.YieldSpread.Resumed
#print axioms JsProof.Test262.YieldSpread.Tick
#print axioms JsProof.Test262.YieldSpread.Step
#print axioms JsProof.Test262.YieldSpread.Ran
#print axioms JsProof.Test262.YieldSpread.Evaluated
#print axioms JsProof.Test262.YieldSpread.unpack
#print axioms JsProof.Test262.YieldSpread.repack
#print axioms JsProof.Test262.YieldSpread.allowed
#print axioms JsProof.Test262.YieldSpread.parsed
#print axioms JsProof.Test262.YieldSpread.visit_dense
#print axioms JsProof.Test262.YieldSpread.spread_dense
#print axioms JsProof.Test262.YieldSpread.exact_array
#print axioms JsProof.Test262.YieldSpread.array_spread
#print axioms JsProof.Test262.YieldSpread.array_spread_run
#print axioms JsProof.Test262.YieldSpread.object_spread
#print axioms JsProof.Test262.YieldSpread.object_spread_run
#print axioms JsProof.Test262.YieldSpread.private_read
#print axioms JsProof.Test262.YieldSpread.private_dispatch
#print axioms JsProof.Test262.YieldSpread.absent_private
#print axioms JsProof.Test262.YieldSpread.advanced
#print axioms JsProof.Test262.YieldSpread.resumed
#print axioms JsProof.Test262.YieldSpread.Resumed.run
#print axioms JsProof.Test262.YieldSpread.Resumed.unique
#print axioms JsProof.Test262.YieldSpread.tick_iff
#print axioms JsProof.Test262.YieldSpread.compare_iff
#print axioms JsProof.Test262.YieldSpread.comparison
#print axioms JsProof.Test262.YieldSpread.probe_verified
#print axioms JsProof.Test262.YieldSpread.verified
#print axioms JsProof.Test262.YieldSpread.launched
#print axioms JsProof.Test262.YieldSpread.checked_before
#print axioms JsProof.Test262.YieldSpread.step_sound
#print axioms JsProof.Test262.YieldSpread.execute_sound
#print axioms JsProof.Test262.YieldSpread.run_sound
#print axioms JsProof.Test262.YieldSpread.success
#print axioms JsProof.Test262.YieldSpread.pass
#print axioms JsProof.Test262.YieldSpread.Advanced.remaining
#print axioms JsProof.Test262.YieldSpread.Advanced.not_done
#print axioms JsProof.Test262.YieldSpread.Resumed.remaining
#print axioms JsProof.Test262.YieldSpread.Resumed.output
#print axioms JsProof.Test262.YieldSpread.Resumed.bound
#print axioms JsProof.Test262.YieldSpread.assign_unchanged
#print axioms JsProof.Test262.YieldSpread.kept
#print axioms JsProof.Test262.YieldSpread.Step.bound
#print axioms JsProof.Test262.YieldSpread.Ran.bound
#print axioms JsProof.Test262.YieldSpread.prepare_remaining
#print axioms JsProof.Test262.YieldSpread.reached_bound
#print axioms JsProof.Test262.YieldSpread.Evaluated.minimum
#print axioms JsProof.Test262.YieldSpread.minimum
#print axioms JsProof.Test262.YieldSpread.snapshot_length
#print axioms JsProof.Test262.YieldSpread.snapshot_index
#print axioms JsProof.Test262.YieldSpread.dense_has_length
#print axioms JsProof.Test262.YieldSpread.committed
#print axioms JsProof.Test262.YieldSpread.ArraySpread.fresh_copy
#print axioms JsProof.Test262.YieldSpread.field_descriptor
#print axioms JsProof.Test262.YieldSpread.relay
#print axioms JsProof.Test262.YieldSpread.ignores_first
#print axioms JsProof.Test262.YieldSpread.done_stays_done
#print axioms JsProof.Test262.YieldSpread.increment_once
#print axioms JsProof.Test262.YieldSpread.fresh_reply
#print axioms JsProof.Test262.YieldSpread.outer_no_linebreak
#print axioms JsProof.Test262.YieldSpread.separated_ellipsis

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

-- Successful definitions and assertions.
example : accepted "var a=[-0,3];var c=0;function* f(){c+=1;yield [...yield];}var i=f();i.next(8);var r=i.next(a);assert.notSameValue(r.value,a);assert.compareArray(r.value,a);assert.sameValue(c,1);" = true := by kernel_rfl
example : accepted "var c=0;function* f(){c+=1;yield {...yield,z:3,...yield yield};}var i=f();i.next();i.next({x:7});i.next({x:8});var r=i.next({z:4});assert.sameValue(r.value.x,7);assert.sameValue(r.value.z,4);assert.sameValue(Object.keys(r.value).length,2);" = true := by kernel_rfl
example : accepted "var n=0;class T{*#items(){n+=1;yield [...yield yield];}get f(){return this.#items;}}const p=new T();assert(!Object.prototype.hasOwnProperty.call(p,'#items'));var i=p.f();i.next();var x=i.next([22]);var r=i.next(x.value);assert.sameValue(r.value[0],22);" = true := by kernel_rfl
example : accepted "var n=0;var T=class{static *#data(){n+=1;yield {...yield};}static get f(){return this.#data;}};var i=T.f();i.next();var r=i.next(null);assert.sameValue(Object.keys(r.value).length,0);" = true := by kernel_rfl
example : accepted "var n=0;var g={*f(){n+=1;yield [...yield];}}.f;var i=g();i.next();i.next([]);var r=i.next();assert.sameValue(r.done,true);assert.sameValue(n,1);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var a=[1];var n=0;function*g(){n+=1;yield [...yield];}var i=g();i.next();var r=i.next(a);assert.sameValue(r.value,a);" = false := by kernel_rfl
example : accepted "var n=0;function*g(){n+=1;yield {...yield,x:3,...yield yield};}var i=g();i.next();i.next({x:1});i.next({x:2});var r=i.next({x:4});assert.sameValue(r.value.x,2);" = false := by kernel_rfl
example : accepted "var n=0;function*g(){n+=1;yield [...yield];}var i=g();i.next();i.next([1]);i.next();assert.sameValue(n,2);" = false := by kernel_rfl
example : accepted "var a=[0];var n=0;function*g(){n+=1;yield [...yield];}var i=g();i.next();var r=i.next([-0]);assert.compareArray(r.value,a);" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted "var n=0;function*g(){n+=1;yield [.. .yield];}var i=g();i.next();i.next([]);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;class T{static *# f(){n+=1;yield [...yield];}static get g(){return this.#f;}}var i=T.g();i.next();i.next([]);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;class T{static *#f(){n+=1;yield [...yield];}static get g(){return this.#z;}}var i=T.g();i.next();i.next([]);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function*g(){n+=1;yield [...yield];}var i=g();i.next();i.next([]);assert.sameValue(n,1) assert.sameValue(n,1);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var n=0;function*g(){n+=1;yield [...yield];}var i=g();i.next();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function*g(){n+=1;yield\n[...yield];}var i=g();i.next();i.next([]);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var g=function*n(){n+=1;yield [...yield];};var i=g();i.next();i.next([]);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function*g(){n+=1;yield {...yield};}var i=g();i.next();i.next({__proto__:null});assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;function*g(){n+=1;yield [...yield];}var i=g();i.next();i.next([1,,3]);assert.sameValue(n,1);" = false := by kernel_rfl


example : Literal.pending (.array 0) = 2 := rfl
example : Literal.pending (.array 1) = 3 := rfl
example : Literal.pending (.object [.spread 0,.field "x" .null,.spread 1]) = 4 := rfl
example : (Status.waiting 1 (.array 7)).remaining (.array 1) = 3 := rfl

end Tests
end JsProof.Test262.YieldSpread
