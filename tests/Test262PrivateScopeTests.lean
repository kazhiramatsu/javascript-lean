import Test262PrivateScope
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.PrivateScope.lexAll
#print axioms JsProof.Test262.Classes.PrivateScope.parse
#print axioms JsProof.Test262.Classes.PrivateScope.Program.check
#print axioms JsProof.Test262.Classes.PrivateScope.Program.run
#print axioms JsProof.Test262.Classes.PrivateScope.Pass
#print axioms JsProof.Test262.Classes.PrivateScope.parsed_observation
#print axioms JsProof.Test262.Classes.PrivateScope.splitBind
#print axioms JsProof.Test262.Classes.PrivateScope.resolves_iff
#print axioms JsProof.Test262.Classes.PrivateScope.shadowed
#print axioms JsProof.Test262.Classes.PrivateScope.inherited_name
#print axioms JsProof.Test262.Classes.PrivateScope.Capture.base_eq
#print axioms JsProof.Test262.Classes.PrivateScope.prepared
#print axioms JsProof.Test262.Classes.PrivateScope.Prepared.lexical
#print axioms JsProof.Test262.Classes.PrivateScope.Prepared.call_only
#print axioms JsProof.Test262.Classes.PrivateScope.stored
#print axioms JsProof.Test262.Classes.PrivateScope.writes_receiver
#print axioms JsProof.Test262.Classes.PrivateScope.executed
#print axioms JsProof.Test262.Classes.PrivateScope.wrong_receiver
#print axioms JsProof.Test262.Classes.PrivateScope.Executed.brand
#print axioms JsProof.Test262.Classes.PrivateScope.Executed.private_cause
#print axioms JsProof.Test262.Classes.PrivateScope.rejects_private_method_write
#print axioms JsProof.Test262.Classes.PrivateScope.methods_before_fields
#print axioms JsProof.Test262.Classes.PrivateScope.callable_fresh
#print axioms JsProof.Test262.Classes.PrivateScope.Plan.change_scope
#print axioms JsProof.Test262.Classes.PrivateScope.Plan.add_scope
#print axioms JsProof.Test262.Classes.PrivateScope.Plan.build_scope
#print axioms JsProof.Test262.Classes.PrivateScope.links_fresh
#print axioms JsProof.Test262.Classes.PrivateScope.fresh_scope
#print axioms JsProof.Test262.Classes.PrivateScope.children_installed
#print axioms JsProof.Test262.Classes.PrivateScope.ready
#print axioms JsProof.Test262.Classes.PrivateScope.constructed
#print axioms JsProof.Test262.Classes.PrivateScope.data_get
#print axioms JsProof.Test262.Classes.PrivateScope.applied
#print axioms JsProof.Test262.Classes.PrivateScope.invoked
#print axioms JsProof.Test262.Classes.PrivateScope.Dispatch.missed
#print axioms JsProof.Test262.Classes.PrivateScope.Dispatch.brand
#print axioms JsProof.Test262.Classes.PrivateScope.getter_applied
#print axioms JsProof.Test262.Classes.PrivateScope.observed
#print axioms JsProof.Test262.Classes.PrivateScope.passed
#print axioms JsProof.Test262.Classes.PrivateScope.completed
#print axioms JsProof.Test262.Classes.PrivateScope.Completes.at_cmd
#print axioms JsProof.Test262.Classes.PrivateScope.Completes.at_throws
#print axioms JsProof.Test262.Classes.PrivateScope.Completes.at_same
#print axioms JsProof.Test262.Classes.PrivateScope.Program.sound
#print axioms JsProof.Test262.Classes.PrivateScope.pass
#print axioms JsProof.Test262.Classes.PrivateScope.Prepared.nearest
#print axioms JsProof.Test262.Classes.PrivateScope.Prepared.receiver
#print axioms JsProof.Test262.Classes.PrivateScope.newly_constructed

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = true := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();let two=new Q();let j=new two.Inner();assert.throws(TypeError,function(){i.read(j);});assert.sameValue(j.read(j),20);assert.sameValue(one.take.call(two),10);" = true := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();let j=new one.Inner();assert.sameValue(i.read(j),20);assert.throws(TypeError,function(){Q.prototype.take.call(i);});" = true := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(one),10);assert.throws(TypeError,function(){i.read(i);});" = true := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}set #z(t){this._v=t;}}}let one=new Q();let i=new one.Inner();assert.throws(TypeError,function(){i.read(i);});" = true := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.throws(TypeError,function(){i.absent(i);});" = true := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}get #z(){return 'a=>b';}}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),'a=>b');" = true := by kernel_rfl
example : accepted "class Q{static set #z(v){return this._v=v;}static T=class{static send(a,v){return a.#z=v;}}}assert.sameValue(Q.T.send(Q,42),42);assert.sameValue(Q._v,42);assert.throws(TypeError,function(){Q.T.send(Q.T,13);});assert.sameValue(Q._v,42);" = true := by kernel_rfl
example : accepted "var Q=class{#j=7;read(){const b=()=>{return this.#j;};return b();}};let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "class Q{#j=7;read(){let q=this;function f(){return q.#j;}return f();}}let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "var Q=class{get #j(){return 7;}read(){const b=()=>{return this.#j;};return b();}};let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "class Q{get #j(){return 7;}read(){let q=this;function f(){return q.#j;}return f();}}let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "var Q=class{#j(){return 7;}read(){const b=()=>{return this.#j();};return b();}};let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "class Q{#j(){return 7;}read(){let q=this;function f(){return q.#j();}return f();}}let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "var Q=class{#j=()=>7;read(){const b=()=>{return this.#j();};return b();}};let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "class Q{#j=()=>7;read(){let q=this;function f(){return q.#j();}return f();}}let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "var Q=class{#j=function(){return 7;};read(){const b=()=>{return this.#j();};return b();}};let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "class Q{#j=function(){return 7;};read(){let q=this;function f(){return q.#j();}return f();}}let a=new Q();assert.sameValue(a.read(),7);assert.throws(TypeError,function(){a.read.call({});});" = true := by kernel_rfl
example : accepted "class Q{#r;put(a,v){return a.#r=v;}get read(){return this.#r;}}let q=new Q();assert.sameValue(q.read,undefined);assert.sameValue(q.put(q,'u'),'u');assert.sameValue(q.read,'u');q.put(q);assert.sameValue(q.read,undefined);" = true := by kernel_rfl
example : accepted "class Q{get #r(){return 4;}put(a,v){return a.#r=v;}get read(){return this.#r;}}let q=new Q();assert.throws(TypeError,function(){q.put(q,5);});assert.sameValue(q.read,4);" = true := by kernel_rfl
example : accepted "class Q{#r(){return 4;}put(a,v){return a.#r=v;}get read(){return this.#r;}}let q=new Q();assert.throws(TypeError,function(){q.put(q,5);});" = true := by kernel_rfl
example : accepted "class Q{static #z='=>';static m(){return this.#z;}}assert.sameValue(Q.m(),'=>');" = true := by kernel_rfl
example : accepted "class Q{#r=0;read(){return this.#r();}}let q=new Q();assert.throws(TypeError,function(){q.read();});" = true := by kernel_rfl
example : accepted "class Q{get #r(){return 3;}read(){return this.#r();}}let q=new Q();assert.throws(TypeError,function(){q.read();});" = true := by kernel_rfl
example : accepted "class Q{static get #r(){return 12;}static read(){const f=()=>{return this.#r;};return f();}}assert.sameValue(Q.read(),12);assert.throws(TypeError,function(){Q.read.call({});});" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),10);" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.throws(TypeError,function(){i.read(i);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(one),10);" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.absent(i),undefined);" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}get #z(){throw new Test262Error();}}}let one=new Q();let i=new one.Inner();assert.throws(TypeError,function(){i.read(i);});" = false := by kernel_rfl
example : accepted "class Q{static set #z(v){return this._v=v;}static T=class{static send(a,v){return a.#z=v;}}}Q.T.send(Q,11);assert.sameValue(Q._v,12);" = false := by kernel_rfl
example : accepted "class Q{#r;put(a,v){return a.#r=v;}get read(){return this.#r;}}let q=new Q();q.put(q,5);assert.sameValue(q.read,undefined);" = false := by kernel_rfl
example : accepted "class Q{#r;put(a,v){return a.#r=v;}get read(){return this.#r;}}let q=new Q();assert.throws(TypeError,function(){q.put(q,5);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();let two=new Q();let j=new two.Inner();assert.sameValue(i.read(j),20);" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;#z;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}static #z;#z;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.# z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#unknown;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#constructor=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a,a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{get read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}set #z(){}}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}get #z(v){}}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(eval){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=001;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=()=>;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=()\n=>1;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=():1;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z(){throw\nnew Test262Error();}}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=1 read(){}}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});let i={};" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});broken(" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return\na.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return// stop\na.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return this.#z + 1;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=()=>20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}get #z(){return 1;}set #z(v){this._v=v;}}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();var i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a=one){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q extends Base{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(one);one.take();});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){throw new TypeError();});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.toString();});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.call();});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.read(null);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){bad.read(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.sameValue(i.read(i),20);assert.sameValue(one.take(),10);assert.throws(TypeError,function(){i.name();});" = false := by kernel_rfl
example : accepted "class Q{#r=()=>4;put(a,v){return a.#r=v;}get read(){return this.#r;}}let q=new Q();assert.throws(TypeError,function(){q.put(q,5);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.throws(TypeError,function(){i.read();});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.throws(TypeError,function(){i.read.call(one);});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();assert.throws(TypeError,function(){i.read(i);one.take();});" = false := by kernel_rfl
example : accepted "class Q{#z=10;take(){return this.#z;}Inner=class{read(a){return a.#z;}#z=20;}}let one=new Q();let i=new one.Inner();let assert={};assert.throws(TypeError,function(){i.read(one);});" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.PrivateScope
