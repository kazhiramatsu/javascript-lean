import Test262ClassNative
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassNative.created
#print axioms JsProof.Test262.ClassNative.failed
#print axioms JsProof.Test262.ClassNative.fits
#print axioms JsProof.Test262.ClassNative.member
#print axioms JsProof.Test262.ClassNative.sliced
#print axioms JsProof.Test262.ClassNative.rejected
#print axioms JsProof.Test262.ClassNative.before_allocation
#print axioms JsProof.Test262.ClassNative.View.initialized
#print axioms JsProof.Test262.ClassNative.View.invalid
#print axioms JsProof.Test262.ClassNative.View.buffer
#print axioms JsProof.Test262.ClassNative.viewed
#print axioms JsProof.Test262.ClassNative.Promise.actual
#print axioms JsProof.Test262.ClassNative.Promise.callable
#print axioms JsProof.Test262.ClassNative.Promise.distinct
#print axioms JsProof.Test262.ClassNative.Promise.checked
#print axioms JsProof.Test262.ClassNative.promised
#print axioms JsProof.Test262.ClassNative.Typed.width
#print axioms JsProof.Test262.ClassNative.Typed.length_checked
#print axioms JsProof.Test262.ClassNative.Typed.one_sound
#print axioms JsProof.Test262.ClassNative.Typed.complete
#print axioms JsProof.Test262.ClassNative.Typed.every_kind
#print axioms JsProof.Test262.ClassNative.Typed.every
#print axioms JsProof.Test262.ClassNative.Octets.byte
#print axioms JsProof.Test262.ClassNative.Octets.read_after
#print axioms JsProof.Test262.ClassNative.Octets.disjoint
#print axioms JsProof.Test262.ClassNative.Octets.read_both
#print axioms JsProof.Test262.ClassNative.Octets.observed
#print axioms JsProof.Test262.ClassNative.stored
#print axioms JsProof.Test262.ClassNative.satisfied
#print axioms JsProof.Test262.ClassNative.accept_sound
#print axioms JsProof.Test262.ClassNative.passBoth
#print axioms JsProof.Test262.ClassNative.lexAll
#print axioms JsProof.Test262.ClassNative.parse
#print axioms JsProof.Test262.ClassNative.Program.both
#print axioms JsProof.Test262.ClassNative.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem chosen_species : accepted "class Buff extends ArrayBuffer {} var a=new Buff(7); var z=a.slice(4,6); assert(z instanceof Buff);assert(z instanceof ArrayBuffer);" Program.both = true :=
  by kernel_rfl

theorem empty_slice : accepted "class Buff extends ArrayBuffer {} var a=new Buff(7); var z=a.slice(7,1); assert(z instanceof Buff);assert(z instanceof ArrayBuffer);" Program.both = true :=
  by kernel_rfl

theorem wrong_membership : accepted "class Buff extends ArrayBuffer {} var a=new Buff(7); var z=a.slice(4,6); assert(a instanceof Buff);assert(z instanceof ArrayBuffer);" Program.both = false :=
  by kernel_rfl

theorem view_slot : accepted "class See extends DataView {} var b=new ArrayBuffer(3); var s=new See(b);assert.sameValue(s.buffer,b);assert.throws(TypeError,function(){new See();});" Program.both = true :=
  by kernel_rfl

theorem wrong_buffer : accepted "class See extends DataView {} var b=new ArrayBuffer(3); var s=new See(b);assert.sameValue(s.buffer,s);assert.throws(TypeError,function(){new See();});" Program.both = false :=
  by kernel_rfl

theorem wrong_error : accepted "class See extends DataView {} var b=new ArrayBuffer(3); var s=new See(b);assert.sameValue(s.buffer,b);assert.throws(ReferenceError,function(){new See();});" Program.both = false :=
  by kernel_rfl

theorem sync_executor : accepted "class Task extends Promise{}assert.throws(TypeError,function(){new Task();});var ran=false;var pair;var p=new Task(function(){ran=true;pair=arguments;});assert(ran);assert.sameValue(pair.length,2);assert.sameValue(typeof pair[0],'function');assert.sameValue(typeof pair[1],'function');" Program.both = true :=
  by kernel_rfl

theorem wrong_arity : accepted "class Task extends Promise{}assert.throws(TypeError,function(){new Task();});var ran=false;var pair;var p=new Task(function(){ran=true;pair=arguments;});assert(ran);assert.sameValue(pair.length,1);assert.sameValue(typeof pair[0],'function');assert.sameValue(typeof pair[1],'function');" Program.both = false :=
  by kernel_rfl

theorem wrong_type : accepted "class Task extends Promise{}assert.throws(TypeError,function(){new Task();});var ran=false;var pair;var p=new Task(function(){ran=true;pair=arguments;});assert(ran);assert.sameValue(pair.length,2);assert.sameValue(typeof pair[0],'object');assert.sameValue(typeof pair[1],'function');" Program.both = false :=
  by kernel_rfl

theorem wrong_write : accepted "class Task extends Promise{}assert.throws(TypeError,function(){new Task();});var ran=false;var pair;var p=new Task(function(){ran=false;pair=arguments;});assert(ran);assert.sameValue(pair.length,2);assert.sameValue(typeof pair[0],'function');assert.sameValue(typeof pair[1],'function');" Program.both = false :=
  by kernel_rfl

theorem unsigned_octets : accepted "class Bin extends Uint8Array{constructor(){super(4);this[2]=257;this[1]=0x1ff;}}var v=new Bin();assert.sameValue(v.length,4,'length');assert.sameValue(v.byteLength,4);assert.sameValue(v[2],1);assert.sameValue(v[1],0xff);assert.sameValue(Object.getPrototypeOf(v),Bin.prototype);assert.sameValue(Object.prototype.toString.call(v),'[object Uint8Array]');" Program.both = true :=
  by kernel_rfl

theorem wrong_word : accepted "class Bin extends Uint8Array{constructor(){super(4);this[2]=257;this[1]=0x1ff;}}var v=new Bin();assert.sameValue(v.length,4,'length');assert.sameValue(v.byteLength,4);assert.sameValue(v[2],1);assert.sameValue(v[1],0x1ff);assert.sameValue(Object.getPrototypeOf(v),Bin.prototype);assert.sameValue(Object.prototype.toString.call(v),'[object Uint8Array]');" Program.both = false :=
  by kernel_rfl

theorem same_index : accepted "class Bin extends Uint8Array{constructor(){super(4);this[1]=257;this[1]=0x1ff;}}var v=new Bin();assert.sameValue(v.length,4,'length');assert.sameValue(v.byteLength,4);assert.sameValue(v[1],1);assert.sameValue(v[1],0xff);assert.sameValue(Object.getPrototypeOf(v),Bin.prototype);assert.sameValue(Object.prototype.toString.call(v),'[object Uint8Array]');" Program.both = false :=
  by kernel_rfl

theorem out_of_bounds : accepted "class Bin extends Uint8Array{constructor(){super(4);this[5]=257;this[1]=0x1ff;}}var v=new Bin();assert.sameValue(v.length,4,'length');assert.sameValue(v.byteLength,4);assert.sameValue(v[5],1);assert.sameValue(v[1],0xff);assert.sameValue(Object.getPrototypeOf(v),Bin.prototype);assert.sameValue(Object.prototype.toString.call(v),'[object Uint8Array]');" Program.both = false :=
  by kernel_rfl

theorem wrong_kind : accepted "class Bin extends Uint8Array{constructor(){super(4);this[2]=257;this[1]=0x1ff;}}var v=new Bin();assert.sameValue(v.length,4,'length');assert.sameValue(v.byteLength,4);assert.sameValue(v[2],1);assert.sameValue(v[1],0xff);assert.sameValue(Object.getPrototypeOf(v),Bin.prototype);assert.sameValue(Object.prototype.toString.call(v),'[object Object]');" Program.both = false :=
  by kernel_rfl

theorem all_elements : accepted "testWithTypedArrayConstructors(function(Kind){class Pixels extends Kind{}var v=new Pixels(4);assert.sameValue(v.length,4);});" Program.helpers = true :=
  by kernel_rfl

theorem missing_super : accepted "testWithTypedArrayConstructors(function(Kind){class A extends Kind{constructor(){}}assert.throws(ReferenceError,function(){new A();});class B extends Kind{constructor(){super();}}new B();});" Program.helpers = true :=
  by kernel_rfl

theorem no_helper : accepted "testWithTypedArrayConstructors(function(Kind){class Pixels extends Kind{}var v=new Pixels(4);assert.sameValue(v.length,4);});" Program.both = false :=
  by kernel_rfl

theorem wrong_length : accepted "testWithTypedArrayConstructors(function(Kind){class Pixels extends Kind{}var v=new Pixels(4);assert.sameValue(v.length,3);});" Program.helpers = false :=
  by kernel_rfl

theorem wrong_reference : accepted "testWithTypedArrayConstructors(function(Kind){class A extends Kind{constructor(){}}assert.throws(Error,function(){new A();});class B extends Kind{constructor(){super();}}new B();});" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.ClassNative
