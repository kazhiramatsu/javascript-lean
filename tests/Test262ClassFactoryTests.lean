import Test262ClassFactoryFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.Factory.Program.check
#print axioms JsProof.Test262.Classes.Factory.Program.success
#print axioms JsProof.Test262.Classes.Factory.parse
#print axioms JsProof.Test262.Classes.Factory.Read.source
#print axioms JsProof.Test262.Classes.Factory.Expected.resolve
#print axioms JsProof.Test262.Classes.Factory.deny
#print axioms JsProof.Test262.Classes.Factory.Pass
#print axioms JsProof.Test262.Classes.Factory.splitBind
#print axioms JsProof.Test262.Classes.Factory.observed
#print axioms JsProof.Test262.Classes.Factory.fenced
#print axioms JsProof.Test262.Classes.Factory.no_hole
#print axioms JsProof.Test262.Classes.Factory.Read.compiled_eval
#print axioms JsProof.Test262.Classes.Factory.parsed
#print axioms JsProof.Test262.Classes.Factory.uses
#print axioms JsProof.Test262.Classes.Factory.attached
#print axioms JsProof.Test262.Classes.Factory.resolved
#print axioms JsProof.Test262.Classes.Factory.result_of
#print axioms JsProof.Test262.Classes.Factory.exposed
#print axioms JsProof.Test262.Classes.Factory.produced
#print axioms JsProof.Test262.Classes.Factory.Program.prepared
#print axioms JsProof.Test262.Classes.Factory.access_of
#print axioms JsProof.Test262.Classes.Factory.denied
#print axioms JsProof.Test262.Classes.Factory.Denied.callee
#print axioms JsProof.Test262.Classes.Factory.Denied.constructor
#print axioms JsProof.Test262.Classes.Factory.Denied.member
#print axioms JsProof.Test262.Classes.Factory.passed
#print axioms JsProof.Test262.Classes.Factory.completed
#print axioms JsProof.Test262.Classes.Factory.Completes.at_cmd
#print axioms JsProof.Test262.Classes.Factory.Passed.domains
#print axioms JsProof.Test262.Classes.Factory.Completes.domains
#print axioms JsProof.Test262.Classes.Factory.Completes.at_throws
#print axioms JsProof.Test262.Classes.Factory.Program.sound
#print axioms JsProof.Test262.Classes.Factory.pass
#print axioms JsProof.Test262.Classes.Factory.Program.Ready.origins
#print axioms JsProof.Test262.Classes.Factory.from_two
#print axioms JsProof.Test262.Classes.Factory.Program.success.thrown
#print axioms JsProof.Test262.Classes.Factory.Program.wrong_realm
#print axioms JsProof.Test262.Classes.Factory.Denied.enforces_domain

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check p.realms)

-- Successful definitions and assertions.
example : accepted "let make=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = true := by kernel_rfl
example : accepted "let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = true := by kernel_rfl
example : accepted "let s=`(class I{static set #n(v){this.last=v;}static use(o,z){return o.#n=z;}})`;let make=function(op){return op(s);};let A=make(eval);let B=make(eval);B.use(B,17);assert.sameValue(B.last,17);assert.throws(TypeError,function(){A.use(B,17);});" = true := by kernel_rfl
example : accepted "let s=`return class I{#n=17;use(){return this.#n;}};`;let make=function(){let build=new Function(s);let C=build();return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = true := by kernel_rfl
example : accepted "let s=`return class I{static get #n(){return 17;}static use(){return this.#n;}};`;let make=function(){let build=new Function(s);return build();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = true := by kernel_rfl
example : accepted "let make=function(){return class I{static #n(){return 17;}static use(){return this.#n();}};};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = true := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(x);let B=make(y);assert.sameValue(B.use(),17);assert.throws(a.global.TypeError,function(){A.use.call(B);});" = true := by kernel_rfl
example : accepted "let s=`return class I{#n=17;use(){return this.#n;}};`;let make=function(){let h=$262.createRealm();let build=new (h.global.Function)(s);let C=build();let obj=new C();obj.realm=h;return obj;};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(A.realm.global.TypeError,function(){A.use.call(B);});" = true := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{set #n(v){this.last=v;}use(o,z){return o.#n=z;}})`;let make=function(op){return new (op(s));};let A=make(y);let B=make(x);B.use(B,17);assert.sameValue(B.last,17);assert.throws(b.global.TypeError,function(){A.use(B,17);});" = true := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{static #n(){return 17;}static use(){return this.#n();}})`;let make=function(op){return op(s);};let A=make(y);let B=make(y);assert.sameValue(B.use(),17);assert.throws(b.global.TypeError,function(){A.use.call(B);});" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "let make=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use();});" = false := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(x);let B=make(y);assert.sameValue(B.use(),17);assert.throws(b.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`return class I{#n=17;use(){return this.#n;}};`;let make=function(){let h=$262.createRealm();let build=new (h.global.Function)(s);let C=build();let obj=new C();obj.realm=h;return obj;};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(B.realm.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(x);let B=make(y);assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let make=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),false);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use();});" = false := by kernel_rfl
example : accepted "let s=`return class I{#n=17;use(){return this.#n;}};`;let make=function(){let h=$262.createRealm();let build=new (h.global.Function)(s);let C=build();let obj=new C();obj.realm=h;return obj;};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(y);let B=make(y);assert.sameValue(B.use(),17);assert.throws(a.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "let make=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let make=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let make=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let A=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let make=function(){const C=class I{#n=17;use(){return this.#m;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let make=function(){const C=class I{#n=17;#n;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let class=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let default=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let x=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(x);let B=make(y);assert.sameValue(B.use(),17);assert.throws(a.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);}); let malformed=;" = false := by kernel_rfl
example : accepted "let s=(class I{#n=17;use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "let s=`(class I{#n=${17};use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`(class I{#n=1\\x37;use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`(class I{#n=17;\ruse(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`(class I{/* */#n=17;use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(){return\nnew (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`return\nclass I{#n=17;use(){return this.#n;}};`;let make=function(){let build=new Function(s);let C=build();return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`return class I extends Other{#n=17;use(){return this.#n;}};`;let make=function(){let build=new Function(s);let C=build();return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let make=function(){const C=class I{#n=17;use(){return\nthis.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let assert=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let make=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call({});});" = false := by kernel_rfl
example : accepted "let eval=`(class I{#n=17;use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(x);let B=make(y);assert.sameValue(B.use(),17);assert.throws(a.global.Error,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`return class I{#n=17;use(){return this.#n;}};`;let make=function(){let h=$262.createRealm();let build=new (h.global.Function)(s);let C=build();let obj=new C();return obj;};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(A.realm.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`return class I{#n=17;use(){return this.#n;}};`;let make=function(){let h=$262.createRealm();let build=new (h.global.eval)(s);let C=build();let obj=new C();obj.realm=h;return obj;};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(A.realm.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`return class I{#n=17;use(){return this.#n;}};`;let make=function(){let h=$262.createRealm();let build=new (h.global.Function)(s);let C=build();let obj=new C();obj.realm=s;return obj;};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(A.realm.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(eval);let B=make(y);assert.sameValue(B.use(),17);assert.throws(a.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let a=$262.createRealm();let b=$262.createRealm();let x=b.global.eval;let y=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(x);let B=make(y);assert.sameValue(B.use(),17);assert.throws(a.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(){return new (eval(s));};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);}); assert.sameValue(A.realm,undefined);" = false := by kernel_rfl
example : accepted "let s=`return class I{#n=17;use(){return this.#n;}};`;let make=function(){let Function=new Function(s);let C=build();return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : accepted "let make=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);A.use();});" = false := by kernel_rfl

def acceptedWith (realms : Bool) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check realms)

example : acceptedWith true "let make=function(){const C=class I{#n=17;use(){return this.#n;}};return new C();};let A=make();let B=make();assert.sameValue(B.use(),17);assert.throws(TypeError,function(){A.use.call(B);});" = false := by kernel_rfl
example : acceptedWith false "let a=$262.createRealm();let b=$262.createRealm();let x=a.global.eval;let y=b.global.eval;let s=`(class I{#n=17;use(){return this.#n;}})`;let make=function(op){return new (op(s));};let A=make(x);let B=make(y);assert.sameValue(B.use(),17);assert.throws(a.global.TypeError,function(){A.use.call(B);});" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.Factory
