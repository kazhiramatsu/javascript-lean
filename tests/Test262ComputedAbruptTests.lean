import Test262ComputedAbruptFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.KeyAbrupt
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.KeyAbrupt.Program.check
#print axioms JsProof.Test262.Classes.KeyAbrupt.Program.run
#print axioms JsProof.Test262.Classes.KeyAbrupt.Pass
#print axioms JsProof.Test262.Classes.KeyAbrupt.Program.Success
#print axioms JsProof.Test262.Classes.KeyAbrupt.parse
#print axioms JsProof.Test262.Classes.KeyAbrupt.lexAll
#print axioms JsProof.Test262.Classes.KeyAbrupt.Matches
#print axioms JsProof.Test262.Classes.KeyAbrupt.Satisfied
#print axioms JsProof.Test262.Classes.KeyAbrupt.Continuation
#print axioms JsProof.Test262.Classes.KeyAbrupt.computed
#print axioms JsProof.Test262.Classes.KeyAbrupt.convertObject
#print axioms JsProof.Test262.Classes.KeyAbrupt.ordinary
#print axioms JsProof.Test262.Classes.KeyAbrupt.splitBind
#print axioms JsProof.Test262.Classes.KeyAbrupt.excludes_harness
#print axioms JsProof.Test262.Classes.KeyAbrupt.descriptor
#print axioms JsProof.Test262.Classes.KeyAbrupt.closure_ready
#print axioms JsProof.Test262.Classes.KeyAbrupt.Evaluation.short
#print axioms JsProof.Test262.Classes.KeyAbrupt.resolve_first
#print axioms JsProof.Test262.Classes.KeyAbrupt.unbound
#print axioms JsProof.Test262.Classes.KeyAbrupt.Fault.detected
#print axioms JsProof.Test262.Classes.KeyAbrupt.Assertion.satisfied
#print axioms JsProof.Test262.Classes.KeyAbrupt.checked
#print axioms JsProof.Test262.Classes.KeyAbrupt.Checked.count
#print axioms JsProof.Test262.Classes.KeyAbrupt.Checked.expected
#print axioms JsProof.Test262.Classes.KeyAbrupt.Program.success
#print axioms JsProof.Test262.Classes.KeyAbrupt.Program.Success.exact
#print axioms JsProof.Test262.Classes.KeyAbrupt.pass
#print axioms JsProof.Test262.Classes.KeyAbrupt.call_not_callable
#print axioms JsProof.Test262.Classes.KeyAbrupt.call_throws
#print axioms JsProof.Test262.Classes.KeyAbrupt.fallback
#print axioms JsProof.Test262.Classes.KeyAbrupt.skip_noncallable
#print axioms JsProof.Test262.Classes.KeyAbrupt.no_exotic_fallback
#print axioms JsProof.Test262.Classes.KeyAbrupt.exotic_object_invalid
#print axioms JsProof.Test262.Classes.KeyAbrupt.Matches.unique
#print axioms JsProof.Test262.Classes.KeyAbrupt.Satisfied.agreement
#print axioms JsProof.Test262.Classes.KeyAbrupt.Satisfied.blocked
#print axioms JsProof.Test262.Classes.KeyAbrupt.Checked.at_assertion

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "var o=Object.create(null);assert.throws(TypeError,function(){class C{get [o](){}}});" = true := by kernel_rfl
example : accepted "function check(){var C=class{[missing]=bad();};}assert.throws(ReferenceError,check);" = true := by kernel_rfl
example : accepted "var fail=function(){throw new Test262Error();};assert.throws(Test262Error,function(){class C{static get [fail()](){}}});" = true := by kernel_rfl
example : accepted "var o={toString:undefined};assert.throws(TypeError,function(){({set [o](x){}});});" = true := by kernel_rfl
example : accepted "var o={[Symbol.toPrimitive]:function(){return {};}};assert.throws(TypeError,function(){0,class{[o]};});" = true := by kernel_rfl
example : accepted "var o={toString:function(){return {};},valueOf:function(){throw new Test262Error();}};function check(){class C{[o]}}assert.throws(Test262Error,check);" = true := by kernel_rfl
example : accepted "var o={};assert.throws(TypeError,function(){class C{[o()]}});" = true := by kernel_rfl
example : accepted "var o={[Symbol.toPrimitive]:0,toString:function(){throw new Test262Error();}};assert.throws(TypeError,function(){class C{static [o]=bad();}});" = true := by kernel_rfl
example : accepted "var o={[Symbol.toPrimitive]:null,toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){class C{set [o](x){}}},\"key\");assert.throws(Test262Error,function(){class C{get [o](){}}});" = true := by kernel_rfl

-- A normal completion or wrong exception prevents success.
example : accepted "var o=Object.create(null);assert.throws(ReferenceError,function(){class C{get [o](){}}});" = false := by kernel_rfl
example : accepted "var o={};assert.throws(Test262Error,function(){class C{get [o](){}}});" = false := by kernel_rfl
example : accepted "var o={toString:function(){return 0;},valueOf:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){class C{get [o](){}}});" = false := by kernel_rfl
example : accepted "var o={[Symbol.toPrimitive]:function(){throw new Test262Error();}};assert.throws(TypeError,function(){class C{get [o](){}}});" = false := by kernel_rfl
example : accepted "var o={};assert.throws(ReferenceError,function(){class C{[o]=bad;}});" = false := by kernel_rfl
example : accepted "var f=function(){return 42;};assert.throws(TypeError,function(){class C{get [f()](){}}});" = false := by kernel_rfl
example : accepted "var o={[Symbol.toPrimitive]:function(){return 0;},toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){class C{get [o](){}}});" = false := by kernel_rfl
example : accepted "assert.throws(TypeError,function(){class C{get [unknown](){}}});" = false := by kernel_rfl
example : accepted "var fail=function(){throw new Test262Error();};assert.throws(ReferenceError,function(){class C{get [fail()](){}}});" = false := by kernel_rfl
example : accepted "var o={[Symbol.toPrimitive]:null,toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){class C{set [o](x){}}},\"key\");assert.throws(TypeError,function(){class C{get [o](){}}});" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "function f(){throw\nnew Test262Error();}assert.throws(TypeError,function(){class C{get [f()](){}}});" = false := by kernel_rfl
example : accepted "var o=Object.create(null);assert.throws(TypeError,function(){class C{get [o+](){}}});" = false := by kernel_rfl
example : accepted "var o=Object.create(null);assert.throws(TypeError,function(){class C{get [o](x){}}});" = false := by kernel_rfl
example : accepted "var o=Object.create(null);assert.throws(TypeError,function(){class C{set [o](){}}});" = false := by kernel_rfl
example : accepted "var o=Object.create(null);assert.throws(TypeError,function(){({static get [o](){}});});" = false := by kernel_rfl
example : accepted "var o=Object.create(null);assert.throws(TypeError,function(){({[o]});});" = false := by kernel_rfl
example : accepted "var o=Object.create(null);assert.throws(TypeError,function(){class C{[o]=;}});" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "assert.throws(TypeError,function(){class C{get [arguments](){}}});" = false := by kernel_rfl
example : accepted "assert.throws(TypeError,function(){class C{get [constructor](){}}});" = false := by kernel_rfl
example : accepted "assert.throws(TypeError,function(){class C{get [globalThis](){}}});" = false := by kernel_rfl
example : accepted "assert.throws(TypeError,function(){class C{get [x$y](){}}});" = false := by kernel_rfl
example : accepted "function check(){class C{get [check()](){}}}assert.throws(TypeError,check);" = false := by kernel_rfl
example : accepted "var o={};assert.throws(ReferenceError,function(){class C{static [o]=bad();}});" = false := by kernel_rfl
example : accepted "var o={};assert.throws(TypeError,function(){class C{get [o.__proto__](){}}});" = false := by kernel_rfl
example : accepted "function f(){return\n42;}assert.throws(TypeError,function(){class C{get [f()](){}}});" = false := by kernel_rfl
example : accepted "var o={get toString(){throw new Test262Error();}};assert.throws(Test262Error,function(){class C{get [o](){}}});" = false := by kernel_rfl
example : accepted "var o={};assert.throws(TypeError,function(){class C{get [new Proxy(o,{})](){}}});" = false := by kernel_rfl
example : accepted "var o=Object.create(null);assert.throws(TypeError,function(){class C{get [o](){}}});oops();" = false := by kernel_rfl


def observations (src : String) : Option (List Observation) := do
  let .ok ts := lexAll src | none
  let p ← parse ts
  let (trace,_) ← p.run
  return trace

theorem unbound_no_initializer : observations "function check(){var C=class{[missing]=bad();};}assert.throws(ReferenceError,check);" =
    some [⟨.reference,[.resolve "missing"]⟩] := by kernel_rfl
#print axioms JsProof.Test262.Classes.KeyAbrupt.Tests.unbound_no_initializer

theorem null_order : observations "var o=Object.create(null);assert.throws(TypeError,function(){class C{get [o](){}}});" =
    some [⟨.typeError,[.resolve "o",.read 3 .exotic,.read 3 .toString,.read 3 .valueOf]⟩] := by kernel_rfl
#print axioms JsProof.Test262.Classes.KeyAbrupt.Tests.null_order

theorem noncallable_no_fallback : observations "var o={[Symbol.toPrimitive]:0,toString:function(){throw new Test262Error();}};assert.throws(TypeError,function(){class C{static [o]=bad();}});" =
    some [⟨.typeError,[.resolve "o",.read 4 .exotic]⟩] := by kernel_rfl
#print axioms JsProof.Test262.Classes.KeyAbrupt.Tests.noncallable_no_fallback

theorem user_receiver : observations "var o={[Symbol.toPrimitive]:function(){return {};}};assert.throws(TypeError,function(){0,class{[o]};});" =
    some [⟨.typeError,[.resolve "o",.read 4 .exotic,.invoke (.object 3) (.object 4) [stringHint]]⟩] := by kernel_rfl
#print axioms JsProof.Test262.Classes.KeyAbrupt.Tests.user_receiver

theorem ordinary_records : observations "var o={toString:function(){return {};},valueOf:function(){throw new Test262Error();}};function check(){class C{[o]}}assert.throws(Test262Error,check);" =
    some [⟨.harness,[.resolve "o",.read 5 .exotic,.read 5 .toString,.invoke (.object 3) (.object 5) [],.read 5 .valueOf,.invoke (.object 4) (.object 5) []]⟩] := by kernel_rfl
#print axioms JsProof.Test262.Classes.KeyAbrupt.Tests.ordinary_records

theorem direct_call : observations "var fail=function(){throw new Test262Error();};assert.throws(Test262Error,function(){class C{static get [fail()](){}}});" =
    some [⟨.harness,[.resolve "fail",.invoke (.object 3) .undef []]⟩] := by kernel_rfl
#print axioms JsProof.Test262.Classes.KeyAbrupt.Tests.direct_call
end Tests
end JsProof.Test262.Classes.KeyAbrupt
