import Test262ShadowEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowEval.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");var other=$262.createRealm().global;var OtherTypeError=other.TypeError;var OtherSyntaxError=other.SyntaxError;var OtherShadowRealm=other.ShadowRealm;var realm=Reflect.construct(OtherShadowRealm,[]);assert.throws(OtherSyntaxError,()=>realm.evaluate(`...`),\"eval\");assert.throws(OtherTypeError,()=>realm.evaluate(`throw new Error()`),\"eval\");assert.throws(OtherTypeError,()=>realm.evaluate(1),\"arg\");const bogus={};assert.throws(OtherTypeError,function(){realm.evaluate.call(bogus,\"(\");},\"receiver\");" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");var other=$262.createRealm().global;var OtherTypeError=other.TypeError;var OtherSyntaxError=other.SyntaxError;var OtherShadowRealm=other.ShadowRealm;var realm=Reflect.construct(OtherShadowRealm,[]);assert.throws(SyntaxError,()=>realm.evaluate(`...`),\"eval\");assert.throws(OtherTypeError,()=>realm.evaluate(`throw new Error()`),\"eval\");assert.throws(OtherTypeError,()=>realm.evaluate(1),\"arg\");const bogus={};assert.throws(OtherTypeError,function(){realm.evaluate.call(bogus,\"(\");},\"receiver\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");var other=$262.createRealm().global;var OtherTypeError=other.TypeError;var OtherSyntaxError=other.SyntaxError;var OtherShadowRealm=other.ShadowRealm;var realm=Reflect.construct(OtherShadowRealm,[]);assert.throws(OtherSyntaxError,()=>realm.evaluate(`...`),\"eval\");assert.throws(OtherTypeError,()=>realm.evaluate(`throw new Error()`),\"eval\");assert.throws(OtherTypeError,()=>realm.evaluate(1),\"arg\");const bogus={};assert.throws(OtherTypeError,function(){realm.evaluate.call(bogus,\"(\");},\"receiver\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`eval('...');`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`\"use strict\"; eval(\"var public = 1;\");`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`throw new TypeError('inner')`),\"eval\");assert.throws(SyntaxError,()=>r.evaluate(`...`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`throw 42`),\"eval\");" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(SyntaxError,()=>r.evaluate(`eval('...');`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`\"use strict\"; eval(\"var public = 1;\");`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`throw new TypeError('inner')`),\"eval\");assert.throws(SyntaxError,()=>r.evaluate(`...`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`throw 42`),\"eval\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`eval('...');`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`\"use strict\"; eval(\"var public = 1;\");`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`throw new TypeError('inner')`),\"eval\");assert.throws(SyntaxError,()=>r.evaluate(`...`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`throw\n42`),\"eval\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(SyntaxError,()=>r.evaluate(` \"use strict\";throw \"first\";function lol(){arguments=1;}`),\"eval\");assert.throws(SyntaxError,()=>r.evaluate(`'use strict';throw \"first\";var public=1;`),\"eval\");" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(SyntaxError,()=>r.evaluate(` \"use strict\" ;throw \"first\";function lol(){arguments=1;}`),\"eval\");assert.throws(SyntaxError,()=>r.evaluate(`'use strict';throw \"first\";var public=1;`),\"eval\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(SyntaxError,()=>r.evaluate(` \"use\\\\\"+\"strict\";throw \"first\";function lol(){arguments=1;}`),\"eval\");assert.throws(SyntaxError,()=>r.evaluate(`'use strict';throw \"first\";var public=1;`),\"eval\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.sameValue(r.evaluate('-0'),-0);assert.sameValue(r.evaluate('1+1'),2);assert.sameValue(r.evaluate('null'),null);assert.sameValue(r.evaluate('{}'),undefined);assert.sameValue(r.evaluate('function fn() {}'),undefined);assert.sameValue(r.evaluate('\"sample\"'),\"sample\");assert(Number.isNaN(r.evaluate(\"NaN\")));" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.sameValue(r.evaluate('-0'),0);assert.sameValue(r.evaluate('1+1'),2);assert.sameValue(r.evaluate('null'),null);assert.sameValue(r.evaluate('{}'),undefined);assert.sameValue(r.evaluate('function fn() {}'),undefined);assert.sameValue(r.evaluate('\"sample\"'),\"sample\");assert(Number.isNaN(r.evaluate(\"NaN\")));" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.sameValue(r.evaluate('-0'),-0);assert.sameValue(r.evaluate('2+1'),2);assert.sameValue(r.evaluate('null'),null);assert.sameValue(r.evaluate('{}'),undefined);assert.sameValue(r.evaluate('function fn() {}'),undefined);assert.sameValue(r.evaluate('\"sample\"'),\"sample\");assert(Number.isNaN(r.evaluate(\"NaN\")));" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`({[Symbol.toPrimitive](){return 'a';},toString(){return 'b';},valueOf(){return 1;}});`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`Object.create(null)`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`[]`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`globalThis`),\"eval\");" = some true := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`({[Symbol.toPrimitive](){return 'a';},toString(){return 'b';},valueOf(){return\n1;}});`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`Object.create(null)`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`[]`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`globalThis`),\"eval\");" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`({[Symbol.toPrimitive](){return ${x};},toString(){return 'b';},valueOf(){return 1;}});`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`Object.create(null)`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`[]`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`globalThis`),\"eval\");" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");var other=$262.createRealm().global;var OtherTypeError=other.TypeError;var OtherSyntaxError=other.SyntaxError;var OtherShadowRealm=other.ShadowRealm;var realm=Reflect.construct(OtherShadowRealm,[]);assert.throws(OtherSyntaxError,()\n=>realm.evaluate(`...`),\"eval\");assert.throws(OtherTypeError,()=>realm.evaluate(`throw new Error()`),\"eval\");assert.throws(OtherTypeError,()=>realm.evaluate(1),\"arg\");const bogus={};assert.throws(OtherTypeError,function(){realm.evaluate.call(bogus,\"(\");},\"receiver\");" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"api\");const r=new ShadowRealm();assert.throws(TypeError,()=>r.evaluate(`eval('...');`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`\"use strict\"; eval(\"var public = 1;\");`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`throw new TypeError('inner')`),\"eval\");assert.throws(SyntaxError,()=>r.evaluate(`...`),\"eval\");assert.throws(TypeError,()=>r.evaluate(`throw 42`),\"eval\");a();" = none := by kernel_rfl

end JsProof.Test262.ShadowEval.Tests

#print axioms JsProof.Test262.ShadowEval.Failure
#print axioms JsProof.Test262.ShadowEval.Failure.kind
#print axioms JsProof.Test262.ShadowEval.origin
#print axioms JsProof.Test262.ShadowEval.constructorId
#print axioms JsProof.Test262.ShadowEval.distinct_errors
#print axioms JsProof.Test262.ShadowEval.Identifies
#print axioms JsProof.Test262.ShadowEval.identifies
#print axioms JsProof.Test262.ShadowEval.SyntaxFault
#print axioms JsProof.Test262.ShadowEval.NonCallable
#print axioms JsProof.Test262.ShadowEval.Cause
#print axioms JsProof.Test262.ShadowEval.Body
#print axioms JsProof.Test262.ShadowEval.Exit
#print axioms JsProof.Test262.ShadowEval.Answer
#print axioms JsProof.Test262.ShadowEval.outward
#print axioms JsProof.Test262.ShadowEval.perform
#print axioms JsProof.Test262.ShadowEval.exact_add
#print axioms JsProof.Test262.ShadowEval.evaluate
#print axioms JsProof.Test262.ShadowEval.Evaluated
#print axioms JsProof.Test262.ShadowEval.evaluate_iff
#print axioms JsProof.Test262.ShadowEval.parse_or_runtime
#print axioms JsProof.Test262.ShadowEval.rejects_object
#print axioms JsProof.Test262.ShadowEval.passes_primitive
#print axioms JsProof.Test262.ShadowEval.lex
#print axioms JsProof.Test262.ShadowEval.quoted
#print axioms JsProof.Test262.ShadowEval.decode
#print axioms JsProof.Test262.ShadowEval.trim
#print axioms JsProof.Test262.ShadowEval.strictDirective
#print axioms JsProof.Test262.ShadowEval.strictBody
#print axioms JsProof.Test262.ShadowEval.thrown
#print axioms JsProof.Test262.ShadowEval.literal
#print axioms JsProof.Test262.ShadowEval.returnText
#print axioms JsProof.Test262.ShadowEval.conversionObject
#print axioms JsProof.Test262.ShadowEval.simple
#print axioms JsProof.Test262.ShadowEval.inner
#print axioms JsProof.Test262.ShadowEval.strict_prefix
#print axioms JsProof.Test262.ShadowEval.inspected
#print axioms JsProof.Test262.ShadowEval.Input
#print axioms JsProof.Test262.ShadowEval.respond
#print axioms JsProof.Test262.ShadowEval.Responded
#print axioms JsProof.Test262.ShadowEval.responded_iff
#print axioms JsProof.Test262.ShadowEval.Expected
#print axioms JsProof.Test262.ShadowEval.accepts
#print axioms JsProof.Test262.ShadowEval.Expected.answer
#print axioms JsProof.Test262.ShadowEval.accepts_iff
#print axioms JsProof.Test262.ShadowEval.Claim
#print axioms JsProof.Test262.ShadowEval.passes
#print axioms JsProof.Test262.ShadowEval.passes_iff
#print axioms JsProof.Test262.ShadowEval.Seen
#print axioms JsProof.Test262.ShadowEval.seen_iff
#print axioms JsProof.Test262.ShadowEval.Seen.each
#print axioms JsProof.Test262.ShadowEval.Program
#print axioms JsProof.Test262.ShadowEval.approved
#print axioms JsProof.Test262.ShadowEval.Reflected
#print axioms JsProof.Test262.ShadowEval.reflected
#print axioms JsProof.Test262.ShadowEval.Observed
#print axioms JsProof.Test262.ShadowEval.approved_iff
#print axioms JsProof.Test262.ShadowEval.outer
#print axioms JsProof.Test262.ShadowEval.expected
#print axioms JsProof.Test262.ShadowEval.invocation
#print axioms JsProof.Test262.ShadowEval.throws
#print axioms JsProof.Test262.ShadowEval.bogus
#print axioms JsProof.Test262.ShadowEval.same
#print axioms JsProof.Test262.ShadowEval.isNaN
#print axioms JsProof.Test262.ShadowEval.statements
#print axioms JsProof.Test262.ShadowEval.parse
#print axioms JsProof.Test262.ShadowEval.Pass
#print axioms JsProof.Test262.ShadowEval.verified
#print axioms JsProof.Test262.ShadowEval.Pass.replay
