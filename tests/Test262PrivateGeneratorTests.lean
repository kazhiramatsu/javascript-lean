import Test262PrivateGenerator
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.PrivateGenerator.nth
#print axioms JsProof.Test262.Classes.PrivateGenerator.lexAll
#print axioms JsProof.Test262.Classes.PrivateGenerator.parse
#print axioms JsProof.Test262.Classes.PrivateGenerator.Program.check
#print axioms JsProof.Test262.Classes.PrivateGenerator.Pass
#print axioms JsProof.Test262.Classes.PrivateGenerator.installGetter
#print axioms JsProof.Test262.Classes.PrivateGenerator.select
#print axioms JsProof.Test262.Classes.PrivateGenerator.Request.invoke
#print axioms JsProof.Test262.Classes.PrivateGenerator.no_private_space
#print axioms JsProof.Test262.Classes.PrivateGenerator.no_initial_joiner
#print axioms JsProof.Test262.Classes.PrivateGenerator.visible_only
#print axioms JsProof.Test262.Classes.PrivateGenerator.front_source
#print axioms JsProof.Test262.Classes.PrivateGenerator.no_yield_break
#print axioms JsProof.Test262.Classes.PrivateGenerator.no_return_break
#print axioms JsProof.Test262.Classes.PrivateGenerator.parsed_call
#print axioms JsProof.Test262.Classes.PrivateGenerator.installed_method
#print axioms JsProof.Test262.Classes.PrivateGenerator.installed_getter
#print axioms JsProof.Test262.Classes.PrivateGenerator.installed_all
#print axioms JsProof.Test262.Classes.PrivateGenerator.Subject.ready
#print axioms JsProof.Test262.Classes.PrivateGenerator.other_receiver
#print axioms JsProof.Test262.Classes.PrivateGenerator.branded
#print axioms JsProof.Test262.Classes.PrivateGenerator.selected
#print axioms JsProof.Test262.Classes.PrivateGenerator.getter_wrong_brand
#print axioms JsProof.Test262.Classes.PrivateGenerator.cell_count
#print axioms JsProof.Test262.Classes.PrivateGenerator.cells_literal
#print axioms JsProof.Test262.Classes.PrivateGenerator.cell_at
#print axioms JsProof.Test262.Classes.PrivateGenerator.materialized
#print axioms JsProof.Test262.Classes.PrivateGenerator.Dense.read
#print axioms JsProof.Test262.Classes.PrivateGenerator.Dense.frame
#print axioms JsProof.Test262.Classes.PrivateGenerator.FrameKept.refl
#print axioms JsProof.Test262.Classes.PrivateGenerator.FrameKept.trans
#print axioms JsProof.Test262.Classes.PrivateGenerator.FrameKept.dense
#print axioms JsProof.Test262.Classes.PrivateGenerator.one_next
#print axioms JsProof.Test262.Classes.PrivateGenerator.all_next
#print axioms JsProof.Test262.Classes.PrivateGenerator.position
#print axioms JsProof.Test262.Classes.PrivateGenerator.Dense.observation
#print axioms JsProof.Test262.Classes.PrivateGenerator.started
#print axioms JsProof.Test262.Classes.PrivateGenerator.Request.executed
#print axioms JsProof.Test262.Classes.PrivateGenerator.Request.Launched.all_steps
#print axioms JsProof.Test262.Classes.PrivateGenerator.Request.Executed.first_cell
#print axioms JsProof.Test262.Classes.PrivateGenerator.Request.Executed.empty
#print axioms JsProof.Test262.Classes.PrivateGenerator.passed
#print axioms JsProof.Test262.Classes.PrivateGenerator.completed
#print axioms JsProof.Test262.Classes.PrivateGenerator.Completes.at_call
#print axioms JsProof.Test262.Classes.PrivateGenerator.Program.sound
#print axioms JsProof.Test262.Classes.PrivateGenerator.pass

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check p.helpers)

-- Successful definitions and assertions.
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "const Q=class {static * #stream(xs){yield* xs;}static get items(){return this.#stream;}};const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{static get items(){return this.#stream;}static * #stream(xs){yield* xs;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([]).next().value,undefined);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([]).next().done,true);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().done,false);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([undefined]).next().done,false);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([true,false]).next().value,true);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([null]).next().value,null);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items(['\\uD800','later']).next().value,'\\uD800');" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([0,]).next().value,0);" = true := by kernel_rfl
example : accepted "class Q{static * #℘(xs){yield* xs;}static get ℘(){return this.#\\u2118;}}const ob=new Q();assert.sameValue(Q.\\u2118([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{static * #\\u{6F}(xs){yield* xs;}static get go(){return this.#o;}}const ob=new Q();assert.sameValue(Q.g\\u{6F}([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{static * #label\\u200C(xs){yield* xs;}static get k\\u200D(){return this.#label‌;}}const ob=new Q();assert.sameValue(Q.k‍([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{static * #_(xs){yield* xs;}static get $(){return this.#_;}}const ob=new Q();assert.sameValue(Q.$([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{static * #prototype(xs){yield* xs;}static get _(){return this.#prototype;}}const ob=new Q();assert.sameValue(Q._([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{v=42;static * #stream(xs){yield* xs;}static get items(){return this.#stream;}m(){return 7}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);assert.sameValue(ob.m(),7);verifyProperty(ob,'v',{value:42,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{static *m(){return 9;}static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);assert.sameValue(Q.m().next().value,9);verifyProperty(Q,'m',{enumerable:false,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{w=4;\nstatic * #stream(xs){yield* xs;}static get items(){return this.#stream;}static get second(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);assert.sameValue(Q.second(['more']).next().value,'more');verifyProperty(ob,'w',{value:4,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{static * #first(xs){yield* xs;}static get g(){return this.#first;}static *#second(ys){yield * ys;}static get other(){return this.#second;}}const ob=new Q();assert.sameValue(Q.g([1,2,3]).next().value,1);assert.sameValue(Q.other([6]).next().value,6);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield /**/ * \n xs;}static get items(){return this . #stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs}static get items(){return this.#stream}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = true := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){// getter\r\nreturn this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,2);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([]).next().done,false);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([0]).next().done,true);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([null]).next().value,undefined);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1]).next().value,'1');" = false := by kernel_rfl
example : accepted "class Q{x=1;static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);verifyProperty(ob,'x',{value:2,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#missing;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #constructor(xs){yield* xs;}static get items(){return this.#constructor;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #\\u200Cfoo(xs){yield* xs;}static get items(){return this.#\\u200Cfoo;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get prototype(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.prototype([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #‍first(xs){yield* xs;}static get items(){return this.#‍first;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * # stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#\nstream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield\n* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield/*\n*/* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(yield){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}static *#stream(z){yield* z;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #o(xs){yield* xs;}static get items(){return this.#o;}static *#\\u{6F}(a){yield* a;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "const Q=class {static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "class Q{static * #stream(xs){yield* other;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return\nthis.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return/*\n*/this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return Q.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{* #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.other([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(ob.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next(2).value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).return().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const assert=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const verifyProperty=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([[1]]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([NaN]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([...[]]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,'.',f()]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static get extra(){return this.#unknown;}static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static other=1;static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static items(){return 2;}static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #\\u006F(xs){yield* xs;}static get items(){return this.#\\u006F;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : accepted "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);throw 1;" = false := by kernel_rfl

def acceptedWith (helpers : Bool) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check helpers)

example : acceptedWith true "class Q{static * #stream(xs){yield* xs;}static get items(){return this.#stream;}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);" = false := by kernel_rfl
example : acceptedWith false "class Q{v=42;static * #stream(xs){yield* xs;}static get items(){return this.#stream;}m(){return 7}}const ob=new Q();assert.sameValue(Q.items([1,2,3]).next().value,1);assert.sameValue(ob.m(),7);verifyProperty(ob,'v',{value:42,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.PrivateGenerator
