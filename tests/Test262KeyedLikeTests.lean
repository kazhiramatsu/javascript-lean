import Test262KeyedLike
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.KeyedLike.lexAll
#print axioms JsProof.Test262.KeyedLike.parse
#print axioms JsProof.Test262.KeyedLike.Program.both
#print axioms JsProof.Test262.KeyedLike.Program.helpers
#print axioms JsProof.Test262.KeyedLike.put_iff
#print axioms JsProof.Test262.KeyedLike.build_iff
#print axioms JsProof.Test262.KeyedLike.Built.no_slot
#print axioms JsProof.Test262.KeyedLike.getter_called
#print axioms JsProof.Test262.KeyedLike.lookup_iff
#print axioms JsProof.Test262.KeyedLike.Captured.gets
#print axioms JsProof.Test262.KeyedLike.has_iff
#print axioms JsProof.Test262.KeyedLike.compile_yields
#print axioms JsProof.Test262.KeyedLike.literal_step
#print axioms JsProof.Test262.KeyedLike.literal_end
#print axioms JsProof.Test262.KeyedLike.generator_next
#print axioms JsProof.Test262.KeyedLike.array_inputs
#print axioms JsProof.Test262.KeyedLike.left_throws
#print axioms JsProof.Test262.KeyedLike.called
#print axioms JsProof.Test262.KeyedLike.create_iff
#print axioms JsProof.Test262.KeyedLike.combine_sound
#print axioms JsProof.Test262.KeyedLike.step_sound
#print axioms JsProof.Test262.KeyedLike.steps_sound
#print axioms JsProof.Test262.KeyedLike.accept_sound
#print axioms JsProof.Test262.KeyedLike.separate
#print axioms JsProof.Test262.KeyedLike.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem sizeGetter : accepted "const a=new Set([4,5]);const b=new class{get size(){return 2;}has(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");}* keys(){throw new Test262Error(\"unreachable\");}};assert.sameValue(a.isSubsetOf(b),true);" Program.both = true :=
  by kernel_rfl

theorem hasOwn : accepted "const a=new Set([4,5]);const b={size:2,has:(v)=>{if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");},keys:function* keys(){yield 5;yield 7;},};assert.sameValue(a.isSubsetOf(b),true);" Program.both = true :=
  by kernel_rfl

theorem ownKeys : accepted "const a=new Set([4,5]);const b={size:2,has:(v)=>{if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");},keys:function* keys(){yield 5;yield 7;},};const c=a.union(b);assert.compareArray([...c],[4,5,7]);assert.sameValue(c instanceof Set,true);" Program.helpers = true :=
  by kernel_rfl

theorem classKeys : accepted "const a=new Set([4,5]);const b=new class{get size(){return 2;}has(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");}* keys(){yield 5;yield 7;}};const c=a.union(b);assert.compareArray([...c],[4,5,7]);assert.sameValue(c instanceof Set,true);" Program.helpers = true :=
  by kernel_rfl

theorem arrayHas : accepted "const a=new Set([4,5]);const b=[8];b.size=2;b.has=function(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");};b.keys=function(){return [-0,5,6].values();};assert.sameValue(a.isSubsetOf(b),true);" Program.both = true :=
  by kernel_rfl

theorem arrayValues : accepted "const a=new Set([4,5]);const b=[8];b.size=2;b.has=function(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");};b.keys=function(){return [-0,5,6].values();};const c=a.union(b);assert.compareArray([...c],[4,5,0,6]);assert.sameValue(c instanceof Set,true);" Program.helpers = true :=
  by kernel_rfl

theorem rawZero : accepted "const a=new Set([4,5]);const b=[8];b.size=2;b.has=function(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");};b.keys=function(){return [-0,5,6].values();};const c=a.union(b);assert.compareArray([...c],[4,5,-0,6]);assert.sameValue(c instanceof Set,true);" Program.helpers = false :=
  by kernel_rfl

theorem unused : accepted "const a=new Set([4,5]);const b=new class{get size(){return 2;}has(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");}* keys(){throw new Test262Error(\"unreachable\");}};const c=a.union(b);assert.compareArray([...c],[4,5,7]);assert.sameValue(c instanceof Set,true);" Program.helpers = false :=
  by kernel_rfl

theorem missingReturn : accepted "const a=new Set([4,5]);const b={size:2,has:(v)=>{if(v===4||v===6)return true;throw new Test262Error(\"unreachable\");},keys:function* keys(){yield 5;yield 7;},};assert.sameValue(a.isSubsetOf(b),true);" Program.both = false :=
  by kernel_rfl

theorem shorter : accepted "const a=new Set([4,5]);const b=new class{get size(){return 1;}has(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");}* keys(){throw new Test262Error(\"unreachable\");}};assert.sameValue(a.isSubsetOf(b),false);" Program.both = true :=
  by kernel_rfl

theorem wrongDirection : accepted "const a=new Set([4,5]);const b=[8];b.size=4;b.has=function(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");};b.keys=function(){return [-0,5,6].values();};assert.sameValue(a.isSupersetOf(b),false);" Program.both = true :=
  by kernel_rfl

theorem noParameter : accepted "const a=new Set([4,5]);const b={size:2,has:()=>{if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");},keys:function* keys(){yield 5;yield 7;},};assert.sameValue(a.isSubsetOf(b),true);" Program.both = false :=
  by kernel_rfl

theorem other : accepted "const a=new Set([4,5]);const b={size:2,has:(v)=>{if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");},keys:function* keys(){yield 5;yield 7;},};assert.sameValue(a.isSubsetOf(a),true);" Program.both = false :=
  by kernel_rfl

theorem yieldLine : accepted "const a=new Set([4,5]);const b={size:2,has:(v)=>{if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");},keys:function* keys(){yield /*\n*/5;yield 7;},};const c=a.union(b);assert.compareArray([...c],[4,5,7]);assert.sameValue(c instanceof Set,true);" Program.helpers = false :=
  by kernel_rfl

theorem breakOr : accepted "const a=new Set([4,5]);const b=new class{get size(){return 2;}has(v){if(v===4| |v===5)return true;throw new Test262Error(\"unreachable\");}* keys(){throw new Test262Error(\"unreachable\");}};assert.sameValue(a.isSubsetOf(b),true);" Program.both = false :=
  by kernel_rfl

theorem withTail : accepted "const a=new Set([4,5]);const b={size:2,has:(v)=>{if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");},keys:function* keys(){yield 5;yield 7;},};const c=a.union(b);assert.compareArray([...c],[4,5,7]);assert.sameValue(c instanceof Set,true);true;" Program.helpers = false :=
  by kernel_rfl

theorem invalidGetter : accepted "const a=new Set([4,5]);const b=new class{get size(){return NaN;}has(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");}* keys(){throw new Test262Error(\"unreachable\");}};assert.sameValue(a.isSubsetOf(b),true);" Program.both = false :=
  by kernel_rfl

theorem sourceMode : accepted "const a=new Set([4,5]);const b=[8];b.size=2;b.has=function(v){if(v===4||v===5)return true;throw new Test262Error(\"unreachable\");};b.keys=function(){return [-0,5,6].values();};const c=a.union(b);assert.compareArray([...c],[4,5,0,6]);assert.sameValue(c instanceof Set,true);" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.KeyedLike
