import Test262ComputedYieldFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.YieldKeys
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.YieldKeys.lexAll
#print axioms JsProof.Test262.Classes.YieldKeys.Read.body
#print axioms JsProof.Test262.Classes.YieldKeys.Read.lower
#print axioms JsProof.Test262.Classes.YieldKeys.Program.check
#print axioms JsProof.Test262.Classes.YieldKeys.parse
#print axioms JsProof.Test262.Classes.YieldKeys.Pass
#print axioms JsProof.Test262.Classes.YieldKeys.splitBind
#print axioms JsProof.Test262.Classes.YieldKeys.Read.one
#print axioms JsProof.Test262.Classes.YieldKeys.Read.lowered
#print axioms JsProof.Test262.Classes.YieldKeys.parsed
#print axioms JsProof.Test262.Classes.YieldKeys.pause_continues
#print axioms JsProof.Test262.Classes.YieldKeys.return_stops
#print axioms JsProof.Test262.Classes.YieldKeys.calls
#print axioms JsProof.Test262.Classes.YieldKeys.resumes
#print axioms JsProof.Test262.Classes.YieldKeys.key_resumes
#print axioms JsProof.Test262.Classes.YieldKeys.afterBuild
#print axioms JsProof.Test262.Classes.YieldKeys.duringBuild
#print axioms JsProof.Test262.Classes.YieldKeys.Program.sound
#print axioms JsProof.Test262.Classes.YieldKeys.pass
#print axioms JsProof.Test262.Classes.YieldKeys.Read.Lowered.length
#print axioms JsProof.Test262.Classes.YieldKeys.uses_index
#print axioms JsProof.Test262.Classes.YieldKeys.Driver.length
#print axioms JsProof.Test262.Classes.YieldKeys.Driver.exhausted
#print axioms JsProof.Test262.Classes.YieldKeys.Program.Passed.exact_count

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = true := by kernel_rfl
example : accepted "function* make() { let o={[yield 10]:1};assert.sameValue(o[yield 12],1); }var it=make();while(it.next().done===false);" = true := by kernel_rfl
example : accepted "function* make() { class A{static [yield 10](){return 1;}}assert.sameValue(A[String(yield 12)](),1); }var it=make();while(it.next().done===false);" = true := by kernel_rfl
example : accepted "function* make() { let A=class{get [yield 10](){return 1;}};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = true := by kernel_rfl
example : accepted "function* make() { class A{static get [yield 10](){return 'test';}}assert.sameValue(A[yield 12],'test'); }var it=make();while(it.next().done===false);" = true := by kernel_rfl
example : accepted "function* make() { let o={[yield 0](){return 1;}};assert.sameValue(o[String(yield 7)](),1); }var it=make();while(it.next().done===false);" = true := by kernel_rfl
example : accepted "function* make() { let o={get [yield 10](){return 1;}};assert.sameValue(o[yield 12],1); }var it=make();while(it.next().done===false);" = true := by kernel_rfl
example : accepted "function* task() { let A=class{[yield 100]=1;};let a=new A();assert.sameValue(a[yield 30],1); }var res=task();while(res.next().done===false);" = true := by kernel_rfl
example : accepted "function* make() { let A=class{[yield\t0]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],2); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let o={[yield 10]:1};assert.sameValue(o[String(yield 12)],undefined); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { class A{static get [yield 10](){return 1;}}assert.sameValue(A[String(yield 12)],null); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let o={[yield 10](){return 'ok';}};assert.sameValue(o[String(yield 12)](),'no'); }var it=make();while(it.next().done===false);" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "function* make() { let A=class{[yield\n10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 01.0]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12x)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield* 0,1]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let o={[yield 10]:1};assert.sameValue(o[yield 12],1); }var it=make();while(it.next().done===false);class Missing {" = false := by kernel_rfl
example : accepted "function* make() { class A{static [yield 10](){return 1;}}assert.sameValue(A[String(yield 12)](),1); }var it=make();while;(it.next().done===false);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next(7).done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===true);" = false := by kernel_rfl
example : accepted "function* it() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=it();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[1]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(undefined)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield* 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 1.1]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield true]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12+1)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[Other(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.throw().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=other();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(other.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done==false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield (10)]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let o={[yield 10]:1};assert.sameValue(o[yield 12],1); }var it=make();while(it.next().done===false);var later=1;" = false := by kernel_rfl
example : accepted "function* make() { let o={[yield\n]:1};assert.sameValue(o[yield 12],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{get [yield 10](){return\n1;}};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl
example : accepted "function* make() { let A=class{[yield 10/*ok*/]=1;};let a=new A();assert.sameValue(a[String(yield 12)],1); }var it=make();while(it.next().done===false);" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.YieldKeys
