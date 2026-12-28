import Test262ClassBound
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassBound.lexAll
#print axioms JsProof.Test262.ClassBound.parse
#print axioms JsProof.Test262.ClassBound.Program.both
#print axioms JsProof.Test262.ClassBound.bound
#print axioms JsProof.Test262.ClassBound.call_rejected
#print axioms JsProof.Test262.ClassBound.omitted
#print axioms JsProof.Test262.ClassBound.one
#print axioms JsProof.Test262.ClassBound.prepend
#print axioms JsProof.Test262.ClassBound.fields_written
#print axioms JsProof.Test262.ClassBound.forwarded
#print axioms JsProof.Test262.ClassBound.created
#print axioms JsProof.Test262.ClassBound.observed
#print axioms JsProof.Test262.ClassBound.step
#print axioms JsProof.Test262.ClassBound.steps
#print axioms JsProof.Test262.ClassBound.check
#print axioms JsProof.Test262.ClassBound.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem prefix_and_suffix : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = true :=
  by kernel_rfl

theorem missing : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var h=B.bind(holder);var u=new h(3);assert.sameValue(u.y,undefined);" = true :=
  by kernel_rfl

theorem old_result : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);var w=new f(6);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = true :=
  by kernel_rfl

theorem actual_before_bound : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,7);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl

theorem missing_creation : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder);assert.throws(TypeError,function(){f();});" = false :=
  by kernel_rfl

theorem unknown_owner : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(m.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl

theorem self_capture : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var x={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== x,true,\"different\");}}var f=B.bind(x,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl

theorem shadowing : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var Object={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== Object,true,\"different\");}}var f=B.bind(Object,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl

theorem wrong_parent : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends B{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl

theorem wrong_this : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this === holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl

theorem non_target : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new j(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl

theorem wrong_proto : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),A.prototype);" = false :=
  by kernel_rfl

theorem unseen : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);v.y=1;" = false :=
  by kernel_rfl

theorem wrong_exception : accepted "class A {constructor(x,y){this.x=x;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(SyntaxError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl

theorem renamed_ctor : accepted "class A {constructor(x,y){this.x=y;this.y=y;}}var holder={};class B extends A{constructor(x,y){super(x,y);assert.sameValue(this !== holder,true,\"different\");}}var f=B.bind(holder,4);assert.throws(TypeError,function(){f(7);});var v=new f(7);assert.sameValue(v.x,4);assert.sameValue(v.y,7);assert.sameValue(Object.getPrototypeOf(v),B.prototype);" = false :=
  by kernel_rfl
end JsProof.Test262.ClassBound
