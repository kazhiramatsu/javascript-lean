import Test262Reflexivity
import Test262Class
import Test262ClassBudget
import Test262ClassAccessors
import Test262ClassAbrupt
import Test262ClassGeneratorLaws
import Test262ClassOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Classes.Tests


private def accepts (source : String) : Bool := Id.run do
  let .ok ts := lexAll source | return false
  let some p := parse ts | return false
  return !p.statements.isEmpty && p.check

theorem later_method :
    accepts "class C { #x = this.#m(); #m(){return 7;} x(){return this.#x;} } let c = new C(); assert.sameValue(c.x(), 7);" = true := by kernel_rfl

theorem owner_across_derived :
    accepts "class C { static #x = 3; static x(){return C.#x;} } class D extends C {} assert.sameValue(D.x(), 3);" = true := by kernel_rfl

theorem static_brand_failure :
    accepts "class C { static #x = 3; static x(){return this.#x;} } class D extends C {} assert.throws(TypeError, function(){D.x();});" = true := by kernel_rfl

theorem impossible_static_result :
    accepts "class C { static #x = 3; static x(){return this.#x;} } class D extends C {} assert.sameValue(D.x(), 3);" = false := by kernel_rfl

theorem exception_keeps_write :
    accepts "class C { #x = 0; #m(){} f(){ this.#x = 1; return this.#m = 2; } x(){ return this.#x; } } let c = new C(); assert.throws(TypeError, function(){ c.f(); }); assert.sameValue(c.x(), 1);" = true := by kernel_rfl

theorem no_implicit_typeError :
    accepts "class C { x(){return this.missing();} } let c = new C(); assert.throws(TypeError, function(){c.x();});" = false := by kernel_rfl

theorem no_silent_end :
    accepts "class C { x(){return 1;} } let c = new C(); assert.sameValue(c.x(),1); effect();" = false := by kernel_rfl

theorem integer_product :
    accepts "class C { static #f(value){return value * 2;} static f(){return this.#f(43);} } assert.sameValue(C.f(),86);" = true := by kernel_rfl

theorem no_integer_truncation :
    accepts "class C { static f(value){return value / 2;} } assert.sameValue(C.f(3),1);" = false := by kernel_rfl

#guard !accepts "class C { static f(value){return value / 0;} } assert.throws(TypeError,function(){ C.f(3); });"
#guard !accepts "class C { static f(value){return value * 2;} } assert.throws(TypeError,function(){ C.f(9007199254740991); });"
theorem paired_reverse_order :
    accepts "var lastValue; class C { set #x(v){lastValue = v;} #other; get #x(){return 9;} x(value){this.#x = value; return this.#x;} } var c = new C(); assert.sameValue(c.x(4),9); assert.sameValue(lastValue,4);" = true := by kernel_rfl

theorem stale_cell_rejected :
    accepts "var lastValue; class C { static set #x(v){lastValue = v;} static put(value){this.#x = value;} } C.put(4); C.put(9); assert.sameValue(lastValue,4);" = false := by kernel_rfl

theorem static_pair_mismatch :
    accepts "var lastValue; class C { static get #x(){return 1;} set #x(v){lastValue = v;} } assert.sameValue(lastValue,undefined);" = false := by kernel_rfl

#guard !accepts "var lastValue; class C { set #x(v){otherValue = v;} } assert.sameValue(lastValue,undefined);"
#guard !accepts "var lastValue; class C { set #x(v){lastValue = v;} set #x(v){lastValue = v;} } assert.sameValue(lastValue,undefined);"
#guard !accepts "var globalThis; class C {} assert.sameValue(globalThis,undefined);"
#guard !accepts "var isNaN; class C {} assert.sameValue(isNaN,undefined);"
#guard !accepts "var lastValue; class C { get #x(){return 1;} set #x(v){lastValue = v;} #x; } assert.sameValue(lastValue,undefined);"
theorem inherited_static_name_rejected :
    accepts "class C { static name(){return 1;} } class D extends C {} assert.sameValue(D.name(),1);" = false := by kernel_rfl

theorem inherited_static_length_rejected :
    accepts "class C { static length(){return 1;} } class D extends C {} assert.sameValue(D.length(),1);" = false := by kernel_rfl

#guard !accepts "class C { m(){return 1;} } verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});"
theorem setter_then_throw :
    accepts ("var lastValue; class C { set #x(v){lastValue = v; throw new Test262Error('after');} " ++
      "put(v){this.#x=v;} } let c=new C(); assert.throws(Test262Error,function(){c.put(17);}); " ++
      "assert.sameValue(lastValue,17); assert.throws(Test262Error,function(){c.put(23);}); " ++
      "assert.sameValue(lastValue,23);") = true := by kernel_rfl

theorem getter_then_throw :
    accepts ("var lastValue; class C { get #x(){lastValue=5; throw new Test262Error();} " ++
      "f(){return this.#x;} } let c=new C(); assert.throws(Test262Error,function(){c.f();}); " ++
      "assert.sameValue(lastValue,5);") = true := by kernel_rfl

theorem base_throws_before_derived :
    accepts ("var lastValue; class C { x=this.g(); } class D extends C { " ++
      "#m=lastValue=9; g(){lastValue=4; throw new Test262Error();} } " ++
      "assert.throws(Test262Error,function(){var d=new D();}); assert.sameValue(lastValue,4);") =
      true := by kernel_rfl

theorem different_exception_rejected :
    accepts "class C { static f(){throw new Test262Error();} } assert.throws(TypeError,function(){C.f();});" =
      false := by kernel_rfl

theorem primitive_throw_rejected :
    accepts "class C { static f(){throw 4;} } assert.throws(Test262Error,function(){C.f();});" =
      false := by kernel_rfl

#guard !accepts "class C { static f(){throw new TypeError();} } assert.throws(Test262Error,function(){C.f();});"
#guard !accepts "class C { static f(){throw\nnew Test262Error();} } assert.throws(Test262Error,function(){C.f();});"
#guard !accepts "class C { static f(){throw new ReferenceError();} } assert.throws(Test262Error,function(){C.f();});"
#guard !accepts "class C { static f(){return throw new Test262Error();} } assert.throws(Test262Error,function(){C.f();});"
#guard !accepts "class C { static f(){return 42;} } assert.throws(Test262Error,function(){C.f();});"
#guard !accepts "class C { static f(){return this.missing();} } assert.throws(Test262Error,function(){C.f();});"
theorem delayed_effects : accepts "var lastValue; class C { *g(v){ lastValue=1; yield v; lastValue=2; yield 5; lastValue=3; return 9; } } let c=new C(); let it=c.g(4); assert.sameValue(lastValue,undefined); assert.sameValue(it.next().value,4); assert.sameValue(lastValue,1); assert.sameValue(it.next().done,false); assert.sameValue(lastValue,2); assert.sameValue(it.next().value,9); assert.sameValue(lastValue,3); assert.sameValue(it.next().done,true); assert.sameValue(it.next().value,undefined);" = true := by kernel_rfl

theorem abrupt_after_yield : accepts "var lastValue; class C { *g(){lastValue=1; yield 3; lastValue=2; throw new Test262Error('stop');} } let c=new C(); const it=c.g(); assert.sameValue(it.next().value,3); assert.sameValue(lastValue,1); assert.throws(Test262Error,function(){it.next();}); assert.sameValue(lastValue,2); assert.sameValue(it.next().done,true); assert.sameValue(it.next().value,undefined);" = true := by kernel_rfl

theorem lost_brand_on_resume : accepts "class C { #x=3; *g(){yield this.#x;} } class D {} let c=new C(); let d=new D(); let it=c.g.call(d); assert.throws(TypeError,function(){it.next();}); assert.sameValue(it.next().done,true);" = true := by kernel_rfl

theorem distinct_iterators : accepts "class C { #x=0; *g(v){this.#x=v; yield this.#x; return this.#x;} } let c=new C(); let it=c.g(4); let gen=c.g(7); assert.sameValue(it.next().value,4); assert.sameValue(gen.next().value,7); assert.sameValue(it.next().value,7); assert.sameValue(gen.next().done,true); assert.sameValue(it.next().done,true);" = true := by kernel_rfl

theorem lexical_static_owner : accepts "class C { static #x=12; static *g(){yield C.#x; return this.#x;} } class D extends C {} const iter=D.g(); assert.sameValue(iter.next().value,12); assert.throws(TypeError,function(){iter.next();}); assert.sameValue(iter.next().done,true);" = true := by kernel_rfl

theorem effect_only_next : accepts "var lastValue; class C { *g(){lastValue=1; yield; lastValue=2; return 5;} } let c=new C(); let it=c.g(); it.next(); assert.sameValue(lastValue,1); assert.sameValue(it.next().value,5); assert.sameValue(lastValue,2);" = true := by kernel_rfl

theorem eager_incorrect : accepts "var lastValue; class C { *g(){lastValue=1; return 5;} } let c=new C(); let it=c.g(); assert.sameValue(lastValue,1);" = false := by kernel_rfl

theorem wrong_completion : accepts "class C { *g(){yield 5; return 7;} } let c=new C(); let it=c.g(); assert.sameValue(it.next().value,5); assert.sameValue(it.next().done,false);" = false := by kernel_rfl

theorem no_duplicate_execution : accepts "class C { *g(){return 5;} } let c=new C(); let it=c.g(); assert.sameValue(it.next().value,5); assert.sameValue(it.next().value,5);" = false := by kernel_rfl

theorem wrong_exception : accepts "class C { *g(){throw new TypeError();} } let c=new C(); let it=c.g(); assert.throws(Test262Error,function(){it.next();});" = false := by kernel_rfl

#guard !accepts "class C { *g(){return 5;} } let c=new C(); assert.sameValue(c.g(),5);"
#guard !accepts "class C { g(){return 5;} } let c=new C(); assert.sameValue(c.g().next().value,5);"
#guard !accepts "class C { *g(){yield* other;} } let c=new C(); assert.sameValue(c.g().next().value,1);"
#guard !accepts "class C { *g(){yield this.#missing;} } let c=new C(); assert.throws(TypeError,function(){c.g().next();});"
#guard !accepts "class C { *g(){yield 1;} } let c=new C(); let it=c.g(); assert.sameValue(it.next(7).value,1);"
#guard !accepts "class C { *g(){yield 1;} } let c=new C(); let it=c.g(); let it=c.g(); assert.sameValue(it.next().value,1);"
#guard !accepts "class C { *g(){yield 1;} } let c=new C(); let it=c.g(); assert.sameValue(it.return().done,true);"
#guard !accepts "class C { *g(){yield 1;} } let c=new C(); let it=c.g(); assert.sameValue(it.next().unknown,1);"
#guard !accepts "class C { *g(){yield 1;} } let c=new C(); assert.sameValue(it.next().value,1);"
#guard !accepts "class C { #x; static #x; static f(){return 1;} } assert.sameValue(C.f(),1);"
#guard !accepts "class C { #o; #\\u{6F}; static f(){return 1;} } assert.sameValue(C.f(),1);"
#guard !accepts "class C { # x; static f(){return 1;} } assert.sameValue(C.f(),1);"
#guard !accepts "class C { #constructor; static f(){return 1;} } assert.sameValue(C.f(),1);"
#guard !accepts "class C { static f(){return 1;} dead(){return this.#x;} } assert.sameValue(C.f(),1);"
#guard !accepts "class C { static f(){return\n1;} } assert.sameValue(C.f(),1);"
#guard !accepts "class C { static f(){return 1;} } assert.sameValue(C.f(),2);"
#guard !accepts "class C { static f(){return 1;} } assert.throws(TypeError,function(){C.f();});"
#guard !accepts "class C { static f(){return this.f();} } assert.throws(TypeError,function(){C.f();});"
#guard !accepts "class C { static #x = 1; static f(){return this.#x;} } class C {} assert.sameValue(C.f(),1);"
#guard !accepts "class C { static f(){ return 1; } } let assert = new C(); assert.sameValue(C.f(),1);"
#guard !accepts "class C { static f(){return 1;} } let c = new C();"
#guard !accepts "class C { static f(){return 1;} } assert.sameValue(C.f(),1); // x\u2028effect()"
#guard !accepts "class C { static f(){return 1;} } assert.sameValue(C.f(),1); /*"

end JsProof.Test262.Classes.Tests

#print axioms JsProof.Test262.Classes.Kind
#print axioms JsProof.Test262.Classes.Token
#print axioms JsProof.Test262.Classes.Tokens
#print axioms JsProof.Test262.Classes.lexAll
#print axioms JsProof.Test262.Classes.Whole
#print axioms JsProof.Test262.Classes.toWhole
#print axioms JsProof.Test262.Classes.toWhole_exact
#print axioms JsProof.Test262.Classes.whole_nat
#print axioms JsProof.Test262.Classes.scaled
#print axioms JsProof.Test262.Classes.scaled_exact
#print axioms JsProof.Test262.Classes.Base
#print axioms JsProof.Test262.Classes.Atom
#print axioms JsProof.Test262.Classes.Action
#print axioms JsProof.Test262.Classes.Body
#print axioms JsProof.Test262.Classes.GeneratorBody
#print axioms JsProof.Test262.Classes.MethodKind
#print axioms JsProof.Test262.Classes.Field
#print axioms JsProof.Test262.Classes.Member
#print axioms JsProof.Test262.Classes.Element
#print axioms JsProof.Test262.Classes.ClassDecl
#print axioms JsProof.Test262.Classes.Invocation
#print axioms JsProof.Test262.Classes.Iteration
#print axioms JsProof.Test262.Classes.Projection
#print axioms JsProof.Test262.Classes.Attempt
#print axioms JsProof.Test262.Classes.Statement
#print axioms JsProof.Test262.Classes.Program
#print axioms JsProof.Test262.Classes.Member.name
#print axioms JsProof.Test262.Classes.Member.hidden
#print axioms JsProof.Test262.Classes.Element.collides
#print axioms JsProof.Test262.Classes.Action.declared
#print axioms JsProof.Test262.Classes.Body.declared
#print axioms JsProof.Test262.Classes.Member.declared
#print axioms JsProof.Test262.Classes.Element.complements
#print axioms JsProof.Test262.Classes.ClassDecl.checked
#print axioms JsProof.Test262.Classes.Read
#print axioms JsProof.Test262.Classes.eat
#print axioms JsProof.Test262.Classes.word
#print axioms JsProof.Test262.Classes.className
#print axioms JsProof.Test262.Classes.localName
#print axioms JsProof.Test262.Classes.terminate
#print axioms JsProof.Test262.Classes.literal
#print axioms JsProof.Test262.Classes.declaration
#print axioms JsProof.Test262.Classes.newBinding
#print axioms JsProof.Test262.Classes.readInvocation
#print axioms JsProof.Test262.Classes.iteratorName
#print axioms JsProof.Test262.Classes.iteratorBinding
#print axioms JsProof.Test262.Classes.iteration
#print axioms JsProof.Test262.Classes.methodName
#print axioms JsProof.Test262.Classes.ownKey
#print axioms JsProof.Test262.Classes.assertion
#print axioms JsProof.Test262.Classes.assertionEnd
#print axioms JsProof.Test262.Classes.cellName
#print axioms JsProof.Test262.Classes.parse
#print axioms JsProof.Test262.Classes.Address
#print axioms JsProof.Test262.Classes.Slot
#print axioms JsProof.Test262.Classes.Code
#print axioms JsProof.Test262.Classes.Activation
#print axioms JsProof.Test262.Classes.IteratorState
#print axioms JsProof.Test262.Classes.Layer
#print axioms JsProof.Test262.Classes.Installed
#print axioms JsProof.Test262.Classes.Memory
#print axioms JsProof.Test262.Classes.Store
#print axioms JsProof.Test262.Classes.Computed
#print axioms JsProof.Test262.Classes.Apply
#print axioms JsProof.Test262.Classes.empty
#print axioms JsProof.Test262.Classes.lookup
#print axioms JsProof.Test262.Classes.findSlot
#print axioms JsProof.Test262.Classes.putSlot
#print axioms JsProof.Test262.Classes.install
#print axioms JsProof.Test262.Classes.privateRead
#print axioms JsProof.Test262.Classes.privateWrite
#print axioms JsProof.Test262.Classes.privateCall
#print axioms JsProof.Test262.Classes.find_put
#print axioms JsProof.Test262.Classes.find_other
#print axioms JsProof.Test262.Classes.different_class
#print axioms JsProof.Test262.Classes.different_receiver
#print axioms JsProof.Test262.Classes.no_prototype
#print axioms JsProof.Test262.Classes.not_property
#print axioms JsProof.Test262.Classes.wrong_brand
#print axioms JsProof.Test262.Classes.field_roundtrip
#print axioms JsProof.Test262.Classes.method_readonly
#print axioms JsProof.Test262.Classes.getter_receiver
#print axioms JsProof.Test262.Classes.setter_receiver
#print axioms JsProof.Test262.Classes.constructorKey
#print axioms JsProof.Test262.Classes.prototypeKey
#print axioms JsProof.Test262.Classes.messageKey
#print axioms JsProof.Test262.Classes.errorPrototype
#print axioms JsProof.Test262.Classes.errorConstructor
#print axioms JsProof.Test262.Classes.errorInstance
#print axioms JsProof.Test262.Classes.ensureErrorClass
#print axioms JsProof.Test262.Classes.throwHarness
#print axioms JsProof.Test262.Classes.isHarnessError
#print axioms JsProof.Test262.Classes.HarnessException
#print axioms JsProof.Test262.Classes.recognized_iff
#print axioms JsProof.Test262.Classes.throw_fresh
#print axioms JsProof.Test262.Classes.nameKey
#print axioms JsProof.Test262.Classes.define
#print axioms JsProof.Test262.Classes.publicMethod
#print axioms JsProof.Test262.Classes.bound
#print axioms JsProof.Test262.Classes.Frame
#print axioms JsProof.Test262.Classes.Frame.address
#print axioms JsProof.Test262.Classes.Frame.eval
#print axioms JsProof.Test262.Classes.perform
#print axioms JsProof.Test262.Classes.bodyRun
#print axioms JsProof.Test262.Classes.applyCode
#print axioms JsProof.Test262.Classes.invoke
#print axioms JsProof.Test262.Classes.lexical_receiver
#print axioms JsProof.Test262.Classes.private_receiver
#print axioms JsProof.Test262.Classes.static_owner
#print axioms JsProof.Test262.Classes.after_effect
#print axioms JsProof.Test262.Classes.abrupt_effect
#print axioms JsProof.Test262.Classes.Initialized
#print axioms JsProof.Test262.Classes.addMethods
#print axioms JsProof.Test262.Classes.defineField
#print axioms JsProof.Test262.Classes.initFields
#print axioms JsProof.Test262.Classes.initLayer
#print axioms JsProof.Test262.Classes.initializeAll
#print axioms JsProof.Test262.Classes.construct
#print axioms JsProof.Test262.Classes.Layout
#print axioms JsProof.Test262.Classes.Layout.start
#print axioms JsProof.Test262.Classes.Layout.update
#print axioms JsProof.Test262.Classes.allocateCode
#print axioms JsProof.Test262.Classes.allocateGenerator
#print axioms JsProof.Test262.Classes.combine
#print axioms JsProof.Test262.Classes.mergeSlot
#print axioms JsProof.Test262.Classes.Layout.add
#print axioms JsProof.Test262.Classes.Layout.build
#print axioms JsProof.Test262.Classes.links
#print axioms JsProof.Test262.Classes.inherited
#print axioms JsProof.Test262.Classes.declare
#print axioms JsProof.Test262.Classes.declarations
#print axioms JsProof.Test262.Classes.methods_first
#print axioms JsProof.Test262.Classes.field_exception
#print axioms JsProof.Test262.Classes.base_success
#print axioms JsProof.Test262.Classes.base_exception
#print axioms JsProof.Test262.Classes.receiver_prototype
#print axioms JsProof.Test262.Classes.Observation
#print axioms JsProof.Test262.Classes.Passed
#print axioms JsProof.Test262.Classes.Observation.accepts
#print axioms JsProof.Test262.Classes.Observation.accepts_iff
#print axioms JsProof.Test262.Classes.Attempt.run
#print axioms JsProof.Test262.Classes.ownCheck
#print axioms JsProof.Test262.Classes.observe
#print axioms JsProof.Test262.Classes.Completes
#print axioms JsProof.Test262.Classes.steps
#print axioms JsProof.Test262.Classes.steps_iff
#print axioms JsProof.Test262.Classes.rejected_unsupported
#print axioms JsProof.Test262.Classes.thrown_required
#print axioms JsProof.Test262.Classes.Program.run
#print axioms JsProof.Test262.Classes.Program.success
#print axioms JsProof.Test262.Classes.Program.run_iff
#print axioms JsProof.Test262.Classes.Program.check
#print axioms JsProof.Test262.Classes.Pass
#print axioms JsProof.Test262.Classes.pass
#print axioms JsProof.Test262.Classes.addMethods_preserves
#print axioms JsProof.Test262.Classes.addMethods_contains
#print axioms JsProof.Test262.Classes.methods_ready_before_first_field
#print axioms JsProof.Test262.Classes.initialized_append
#print axioms JsProof.Test262.Classes.failed_append
#print axioms JsProof.Test262.Classes.fieldLayer
#print axioms JsProof.Test262.Classes.one_field
#print axioms JsProof.Test262.Classes.inherited_pair
#print axioms JsProof.Test262.Classes.before_super_return
#print axioms JsProof.Test262.Classes.Extends
#print axioms JsProof.Test262.Classes.Extends.same
#print axioms JsProof.Test262.Classes.Extends.bind
#print axioms JsProof.Test262.Classes.Extends.after
#print axioms JsProof.Test262.Classes.Preserves
#print axioms JsProof.Test262.Classes.Preserves.action
#print axioms JsProof.Test262.Classes.Preserves.body
#print axioms JsProof.Test262.Classes.depth_add
#print axioms JsProof.Test262.Classes.Preserves.fields
#print axioms JsProof.Test262.Classes.Preserves.layer
#print axioms JsProof.Test262.Classes.Preserves.layers
#print axioms JsProof.Test262.Classes.Preserves.construction
#print axioms JsProof.Test262.Classes.Preserves.declare
#print axioms JsProof.Test262.Classes.Preserves.declarations
#print axioms JsProof.Test262.Classes.Preserves.invoke
#print axioms JsProof.Test262.Classes.Preserves.generator
#print axioms JsProof.Test262.Classes.Preserves.resume
#print axioms JsProof.Test262.Classes.Preserves.attempt
#print axioms JsProof.Test262.Classes.Preserves.observation
#print axioms JsProof.Test262.Classes.Completes.more
#print axioms JsProof.Test262.Classes.Program.more
#print axioms JsProof.Test262.Classes.merge_pair
#print axioms JsProof.Test262.Classes.incompatible_pair
#print axioms JsProof.Test262.Classes.merged_getter
#print axioms JsProof.Test262.Classes.merged_setter
#print axioms JsProof.Test262.Classes.saved
#print axioms JsProof.Test262.Classes.captureBody
#print axioms JsProof.Test262.Classes.capture_call
#print axioms JsProof.Test262.Classes.accessor_effect
#print axioms JsProof.Test262.Classes.captured_visible
#print axioms JsProof.Test262.Classes.getter_throws
#print axioms JsProof.Test262.Classes.setter_throws
#print axioms JsProof.Test262.Classes.captureThenRaise
#print axioms JsProof.Test262.Classes.setter_effect_before_throw
#print axioms JsProof.Test262.Classes.field_throws
#print axioms JsProof.Test262.Classes.layer_throws
#print axioms JsProof.Test262.Classes.thrown_harness_required
#print axioms JsProof.Test262.Classes.distinct_type_error
#print axioms JsProof.Test262.Classes.distinct_primitive
#print axioms JsProof.Test262.Classes.Generators.Result
#print axioms JsProof.Test262.Classes.Generators.Result.project
#print axioms JsProof.Test262.Classes.Generators.Returned
#print axioms JsProof.Test262.Classes.Generators.status
#print axioms JsProof.Test262.Classes.Generators.transition
#print axioms JsProof.Test262.Classes.Generators.allocate
#print axioms JsProof.Test262.Classes.Generators.start
#print axioms JsProof.Test262.Classes.Generators.bindName
#print axioms JsProof.Test262.Classes.Generators.resolve
#print axioms JsProof.Test262.Classes.Generators.frame
#print axioms JsProof.Test262.Classes.Generators.splitBody
#print axioms JsProof.Test262.Classes.Generators.finish
#print axioms JsProof.Test262.Classes.Generators.execute
#print axioms JsProof.Test262.Classes.Generators.next
#print axioms JsProof.Test262.Classes.Generators.resume
#print axioms JsProof.Test262.Classes.Generators.status_transition
#print axioms JsProof.Test262.Classes.Generators.status_other
#print axioms JsProof.Test262.Classes.Generators.suspended_start
#print axioms JsProof.Test262.Classes.Generators.reentrant
#print axioms JsProof.Test262.Classes.Generators.exhausted
#print axioms JsProof.Test262.Classes.Generators.start_unchanged
#print axioms JsProof.Test262.Classes.Generators.Awaiting
#print axioms JsProof.Test262.Classes.Generators.run_awaiting
#print axioms JsProof.Test262.Classes.Generators.executed
#print axioms JsProof.Test262.Classes.Generators.yielded
#print axioms JsProof.Test262.Classes.Generators.returned
#print axioms JsProof.Test262.Classes.Generators.thrown
#print axioms JsProof.Test262.Classes.Generators.type_error
#print axioms JsProof.Test262.Classes.Generators.same_next_required
#print axioms JsProof.Test262.Classes.Tests.later_method
#print axioms JsProof.Test262.Classes.Tests.owner_across_derived
#print axioms JsProof.Test262.Classes.Tests.static_brand_failure
#print axioms JsProof.Test262.Classes.Tests.impossible_static_result
#print axioms JsProof.Test262.Classes.Tests.exception_keeps_write
#print axioms JsProof.Test262.Classes.Tests.no_implicit_typeError
#print axioms JsProof.Test262.Classes.Tests.no_silent_end
#print axioms JsProof.Test262.Classes.Tests.integer_product
#print axioms JsProof.Test262.Classes.Tests.no_integer_truncation
#print axioms JsProof.Test262.Classes.Tests.paired_reverse_order
#print axioms JsProof.Test262.Classes.Tests.stale_cell_rejected
#print axioms JsProof.Test262.Classes.Tests.static_pair_mismatch
#print axioms JsProof.Test262.Classes.Tests.inherited_static_name_rejected
#print axioms JsProof.Test262.Classes.Tests.inherited_static_length_rejected
#print axioms JsProof.Test262.Classes.Tests.setter_then_throw
#print axioms JsProof.Test262.Classes.Tests.getter_then_throw
#print axioms JsProof.Test262.Classes.Tests.base_throws_before_derived
#print axioms JsProof.Test262.Classes.Tests.different_exception_rejected
#print axioms JsProof.Test262.Classes.Tests.primitive_throw_rejected
#print axioms JsProof.Test262.Classes.Tests.delayed_effects
#print axioms JsProof.Test262.Classes.Tests.abrupt_after_yield
#print axioms JsProof.Test262.Classes.Tests.lost_brand_on_resume
#print axioms JsProof.Test262.Classes.Tests.distinct_iterators
#print axioms JsProof.Test262.Classes.Tests.lexical_static_owner
#print axioms JsProof.Test262.Classes.Tests.effect_only_next
#print axioms JsProof.Test262.Classes.Tests.eager_incorrect
#print axioms JsProof.Test262.Classes.Tests.wrong_completion
#print axioms JsProof.Test262.Classes.Tests.no_duplicate_execution
#print axioms JsProof.Test262.Classes.Tests.wrong_exception
