import Test262Heritage
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Heritage.lexed_arrow
#print axioms JsProof.Test262.Heritage.parse
#print axioms JsProof.Test262.Heritage.Program.check
#print axioms JsProof.Test262.Heritage.Pass
#print axioms JsProof.Test262.Heritage.describe
#print axioms JsProof.Test262.Heritage.lexAll
#print axioms JsProof.Test262.Heritage.parsed_family
#print axioms JsProof.Test262.Heritage.from_get
#print axioms JsProof.Test262.Heritage.path_iff
#print axioms JsProof.Test262.Heritage.membership
#print axioms JsProof.Test262.Heritage.allocation
#print axioms JsProof.Test262.Heritage.derived_edges
#print axioms JsProof.Test262.Heritage.native_allocation
#print axioms JsProof.Test262.Heritage.native_fresh
#print axioms JsProof.Test262.Heritage.native_preserves_heritage
#print axioms JsProof.Test262.Heritage.no_elements
#print axioms JsProof.Test262.Heritage.explicit_trace
#print axioms JsProof.Test262.Heritage.forwarding
#print axioms JsProof.Test262.Heritage.uninitialized
#print axioms JsProof.Test262.Heritage.primitive_return
#print axioms JsProof.Test262.Heritage.defaults_use_parent
#print axioms JsProof.Test262.Heritage.successful_parent
#print axioms JsProof.Test262.Heritage.successful_edges
#print axioms JsProof.Test262.Heritage.links_valid
#print axioms JsProof.Test262.Heritage.attempted
#print axioms JsProof.Test262.Heritage.constructed
#print axioms JsProof.Test262.Heritage.missing_super
#print axioms JsProof.Test262.Heritage.checked_path
#print axioms JsProof.Test262.Heritage.accept_iff
#print axioms JsProof.Test262.Heritage.never_unsupported
#print axioms JsProof.Test262.Heritage.step_iff
#print axioms JsProof.Test262.Heritage.Runs.instance_path
#print axioms JsProof.Test262.Heritage.Runs.created
#print axioms JsProof.Test262.Heritage.Runs.caught
#print axioms JsProof.Test262.Heritage.steps_iff
#print axioms JsProof.Test262.Heritage.Completes.at_statement
#print axioms JsProof.Test262.Heritage.Program.check_iff
#print axioms JsProof.Test262.Heritage.pass
#print axioms JsProof.Test262.Heritage.describe_failure
#print axioms JsProof.Test262.Heritage.default_failure
#print axioms JsProof.Test262.Heritage.construct_failure
#print axioms JsProof.Test262.Heritage.Runs.caught_reason

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

-- Successful definitions and assertions.
example : accepted "class A extends Array{} class B extends Array{} const a=new A(); assert(a instanceof A);assert(a instanceof Array);assert(!(a instanceof B));" = true := by kernel_rfl
example : accepted "const X=class extends WeakRef{}\nlet z=new X({});assert(z instanceof X);" = true := by kernel_rfl
example : accepted "class Y extends AggregateError{} const z=new Y([]); assert(z instanceof AggregateError);" = true := by kernel_rfl
example : accepted "class P extends Promise{constructor(run){super(run);}}const p=new P(()=>{});assert(p instanceof P);" = true := by kernel_rfl
example : accepted "class F extends Function{} var f=new F();assert(f instanceof Function);" = true := by kernel_rfl
example : accepted "class Kind extends TypeError{}const err=new Kind('oops//retained');assert(err instanceof Kind);" = true := by kernel_rfl
example : accepted "class B extends BigInt{}assert.throws(TypeError,function(){new B(1);});" = true := by kernel_rfl
example : accepted "class S extends Symbol{constructor(){super();}}assert.throws(TypeError,function(){new S();});" = true := by kernel_rfl
example : accepted "class A extends Object{constructor(){return null;}}assert.throws(TypeError,function(){new A();});" = true := by kernel_rfl
example : accepted "class A extends Object{constructor(){return undefined;}}assert.throws(ReferenceError,function(){new A();});" = true := by kernel_rfl
example : accepted "class A extends Date{constructor(){}}//constructor\nassert.throws(ReferenceError,function(){new A(0);});" = true := by kernel_rfl
example : accepted "class Q extends DataView{constructor(b){super(b);}}var store=new ArrayBuffer(4);var view=new Q(store);assert(view instanceof DataView);" = true := by kernel_rfl
example : accepted "class U extends Uint8ClampedArray{constructor(x){super(x);}}var u=new U();assert(u instanceof Uint8ClampedArray);" = true := by kernel_rfl
example : accepted "class W extends Object{} var arg=new ArrayBuffer(1);var obj=new W(arg);assert(obj instanceof W);" = true := by kernel_rfl
example : accepted "let Q=class extends Map {};// unmatched quote '\r\nvar q=new Q();assert(q instanceof Q);" = true := by kernel_rfl
example : accepted "class S extends String{}const s=new S('escaped\\'//pair');assert(s instanceof S);//end" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class C extends Array{}var x=new C();assert(!(x instanceof Array));" = false := by kernel_rfl
example : accepted "class C extends Object{}class D extends Object{}var x=new C();assert(x instanceof D);" = false := by kernel_rfl
example : accepted "class Q extends Error{constructor(){}}assert.throws(TypeError,function(){new Q();});" = false := by kernel_rfl
example : accepted "class Q extends Object{constructor(){return false;}}assert.throws(ReferenceError,function(){new Q();});" = false := by kernel_rfl
example : accepted "class Q extends TypeError{constructor(){super();}}assert.throws(TypeError,function(){new Q();});" = false := by kernel_rfl

-- Invalid source, including a newline before an arrow.
example : accepted "class H extends Promise{}const v=new H(()\n=>{});assert(v instanceof H);" = false := by kernel_rfl
example : accepted "class H extends Promise{}const v=new H(()// comment\r=>{});assert(v instanceof H);" = false := by kernel_rfl
example : accepted "const R=class extends Object{} const r=new R();assert(r instanceof R);" = false := by kernel_rfl
example : accepted "class R extends Object{}class R extends Object{}const r=new R();assert(r instanceof R);" = false := by kernel_rfl
example : accepted "class R extends Object{}let r=new R();var r=new R();assert(r instanceof R);" = false := by kernel_rfl
example : accepted "class C extends Object{constructor(eval){super(eval);}}const x=new C();assert(x instanceof C);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "class R extends Function{}const f=new R('return 1');assert(f instanceof Function);" = false := by kernel_rfl
example : accepted "class R extends TypeError{constructor(){return// ASI\n 1;}}assert.throws(TypeError,function(){new R();});" = false := by kernel_rfl
example : accepted "class R extends Object{constructor(){return\n 1;}}assert.throws(ReferenceError,function(){new R();});" = false := by kernel_rfl
example : accepted "class R extends Object{constructor(){return {};}}var x=new R();assert(!(x instanceof R));" = false := by kernel_rfl
example : accepted "class A extends Date{}assert.throws(TypeError,function(){new A(1);});" = false := by kernel_rfl
example : accepted "class P extends Promise{}assert.throws(TypeError,function(){new P();});" = false := by kernel_rfl
example : accepted "class W extends WeakRef{}assert.throws(TypeError,function(){new W(1);});" = false := by kernel_rfl
example : accepted "class R extends Map{}assert.throws(TypeError,function(){new R(nonexistent);});" = false := by kernel_rfl
example : accepted "class X extends Array{constructor(x){super(y);}}var x=new X();assert(x instanceof X);" = false := by kernel_rfl
example : accepted "class Q extends Number{}var assert=new Q();assert(assert instanceof Q);" = false := by kernel_rfl
example : accepted "class C extends Array{}var x=new C();assert(x instanceof Array);x.push(1);" = false := by kernel_rfl
example : accepted "class X extends Error{}var x=new X();assert(x instanceof Error);throw 0;" = false := by kernel_rfl
example : accepted "class C extends Number{}var x=new C();assert(x instanceof Array);" = false := by kernel_rfl
example : accepted "class X extends Proxy{}var x=new X();assert(x instanceof X);" = false := by kernel_rfl
example : accepted "class Object extends Object{}var x=new Object();assert(x instanceof Object);" = false := by kernel_rfl
example : accepted "class S extends Set{}const x=new T();class T extends Set{}assert(x instanceof T);" = false := by kernel_rfl
example : accepted "class B extends ArrayBuffer{}var b=new B(2048);assert(b instanceof B);" = false := by kernel_rfl
example : accepted "class C extends Number{}var x=new C();" = false := by kernel_rfl
example : accepted "class C extends Number{}// only assertion assert(x instanceof C);" = false := by kernel_rfl
example : accepted "class C extends Number{}var x=new C();// comment\u2028assert(x instanceof C);" = false := by kernel_rfl
example : accepted "class Q extends Array{}var q=new Q(01);assert(q instanceof Array);" = false := by kernel_rfl

-- A missing argument and a forwarded undefined are observably distinct.
example : describe .array .absent = some (.ok (.array 0)) := rfl
example : describe .array (passParam .absent) = some (.ok (.array 1)) := rfl

end Tests

end JsProof.Test262.Heritage
