import Test262SmSuperEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperEval.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class base { constructor() {} getValue(){return this._prop} setValue(v){this._prop=v} }\nclass derived extends base { constructor(){super()} get a(){return super.getValue()} set a(v){super.setValue(v)}\nget b(){return eval(\"super.getValue();\")} set b(v){eval('super.setValue(v)')}\ntest(){this.a=7;assert.sameValue(this.a,7);assert.sameValue(this.b,7);this.b=0;assert.sameValue(this.b,0)} }\nvar derivedInstance=new derived(); derivedInstance.test();" = some true := by kernel_rfl
example : inspect "class base { constructor() {} getValue(){return this._prop} setValue(v){this._prop=v} }\nclass derived extends base { constructor(){super()} get a(){return super.getValue()} set a(v){super.setValue(v)}\nget b(){return eval(\"super.getValue();\")} set b(v){eval('super.setValue(v)')}\ntest(){this.a=7;assert.sameValue(this.a,7);assert.sameValue(this.b,6);this.b=0;assert.sameValue(this.b,0)} }\nvar derivedInstance=new derived(); derivedInstance.test();" = some false := by kernel_rfl
example : inspect "class base { constructor() {} getValue(){return this._prop} setValue(v){this._prop=v} }\nclass derived extends base { constructor(){super()} get a(){return super.getValue()} set a(v){super.setValue(v)}\nget b(){return eval(\"super.getValue();\")} set b(v){eval('super.setValue(w)')}\ntest(){this.a=7;assert.sameValue(this.a,7);assert.sameValue(this.b,7);this.b=0;assert.sameValue(this.b,0)} }\nvar derivedInstance=new derived(); derivedInstance.test();" = some false := by kernel_rfl
example : inspect "class base { constructor() {} getValue(){return this._prop} setValue(v){this._prop=v} }\nclass derived extends base { constructor(){super()} get a(){return\nsuper.getValue()} set a(v){super.setValue(v)}\nget b(){return eval(\"super.getValue();\")} set b(v){eval('super.setValue(v)')}\ntest(){this.a=7;assert.sameValue(this.a,7);assert.sameValue(this.b,7);this.b=0;assert.sameValue(this.b,0)} }\nvar derivedInstance=new derived(); derivedInstance.test();" = none := by kernel_rfl
example : inspect "let derivedInstance;\nclass base {constructor(){} method(a,b,c){assert.sameValue(this,derivedInstance);this.methodCalled=true;assert.sameValue(a,9);assert.sameValue(b,0);assert.sameValue(c,4)}\nget prop(){assert.sameValue(this,derivedInstance);this.getterCalled=true;return this._prop}\nset prop(val){assert.sameValue(this,derivedInstance);this.setterCalled=true;this._prop=val}}\nclass derived extends base{constructor(){super()} method(){throw \"m\"} get prop(){throw \"g\"} set prop(v){throw \"s\"}\ntest(){this.reset();let spread=[9,0,4];super.method(...spread);super.prop++;this.asserts()}\ntestInEval(){this.reset();eval('super.method(9,0,4);super.prop++;');this.asserts()}\ntestInArrow(){this.reset();(()=>(super.method(9,0,4),super.prop++))();this.asserts()}\nreset(){this._prop=0;this.methodCalled=false;this.setterCalled=false;this.getterCalled=false}\nasserts(){assert.sameValue(this.methodCalled,true); assert.sameValue(this.getterCalled,true);assert.sameValue(this.setterCalled,true);assert.sameValue(this._prop,1)} }\nderivedInstance=new derived(); derivedInstance.test();derivedInstance.testInEval();derivedInstance.testInArrow()" = some true := by kernel_rfl
example : inspect "let derivedInstance;\nclass base {constructor(){} method(a,b,c){assert.sameValue(this,derivedInstance);this.methodCalled=true;assert.sameValue(a,9);assert.sameValue(b,0);assert.sameValue(c,4)}\nget prop(){assert.sameValue(this,derivedInstance);this.getterCalled=true;return this._prop}\nset prop(val){assert.sameValue(this,derivedInstance);this.setterCalled=true;this._prop=val}}\nclass derived extends base{constructor(){super()} method(){throw \"m\"} get prop(){throw \"g\"} set prop(v){throw \"s\"}\ntest(){this.reset();let spread=[9,4,0];super.method(...spread);super.prop++;this.asserts()}\ntestInEval(){this.reset();eval('super.method(9,0,4);super.prop++;');this.asserts()}\ntestInArrow(){this.reset();(()=>(super.method(9,0,4),super.prop++))();this.asserts()}\nreset(){this._prop=0;this.methodCalled=false;this.setterCalled=false;this.getterCalled=false}\nasserts(){assert.sameValue(this.methodCalled,true); assert.sameValue(this.getterCalled,true);assert.sameValue(this.setterCalled,true);assert.sameValue(this._prop,1)} }\nderivedInstance=new derived(); derivedInstance.test();derivedInstance.testInEval();derivedInstance.testInArrow()" = some false := by kernel_rfl
example : inspect "let derivedInstance;\nclass base {constructor(){} method(a,b,c){assert.sameValue(this,derivedInstance);this.methodCalled=true;assert.sameValue(a,9);assert.sameValue(b,0);assert.sameValue(c,4)}\nget prop(){assert.sameValue(this,derivedInstance);this.getterCalled=true;return this._prop}\nset prop(val){assert.sameValue(this,derivedInstance);this.setterCalled=true;this._prop=val}}\nclass derived extends base{constructor(){super()} method(){throw \"m\"} get prop(){throw \"g\"} set prop(v){throw \"s\"}\ntest(){this.reset();let spread=[9,0,4];super.method(...spread);super.prop++;this.asserts()}\ntestInEval(){this.reset();eval('super.method(9,1,4);super.prop++;');this.asserts()}\ntestInArrow(){this.reset();(()=>(super.method(9,0,4),super.prop++))();this.asserts()}\nreset(){this._prop=0;this.methodCalled=false;this.setterCalled=false;this.getterCalled=false}\nasserts(){assert.sameValue(this.methodCalled,true); assert.sameValue(this.getterCalled,true);assert.sameValue(this.setterCalled,true);assert.sameValue(this._prop,1)} }\nderivedInstance=new derived(); derivedInstance.test();derivedInstance.testInEval();derivedInstance.testInArrow()" = some false := by kernel_rfl
example : inspect "let derivedInstance;\nclass base {constructor(){} method(a,b,c){assert.sameValue(this,derivedInstance);this.methodCalled=true;assert.sameValue(a,9);assert.sameValue(b,0);assert.sameValue(c,4)}\nget prop(){assert.sameValue(this,derivedInstance);this.getterCalled=true;return this._prop}\nset prop(val){assert.sameValue(this,derivedInstance);this.setterCalled=true;this._prop=val}}\nclass derived extends base{constructor(){super()} method(){throw \"m\"} get prop(){throw \"g\"} set prop(v){throw \"s\"}\ntest(){this.reset();let spread=[9,0,4];super.method(...spread);super.prop++;this.asserts()}\ntestInEval(){this.reset();eval('super.method(9,0,4);super.prop++;');this.asserts()}\ntestInArrow(){this.reset();(()=>(super.method(9,0,4),super.prop\n++))();this.asserts()}\nreset(){this._prop=0;this.methodCalled=false;this.setterCalled=false;this.getterCalled=false}\nasserts(){assert.sameValue(this.methodCalled,true); assert.sameValue(this.getterCalled,true);assert.sameValue(this.setterCalled,true);assert.sameValue(this._prop,1)} }\nderivedInstance=new derived(); derivedInstance.test();derivedInstance.testInEval();derivedInstance.testInArrow()" = none := by kernel_rfl
example : inspect "let derivedInstance;\nclass base {constructor(){} method(a,b,c){assert.sameValue(this,derivedInstance);this.methodCalled=true;assert.sameValue(a,9);assert.sameValue(b,0);assert.sameValue(c,4)}\nget prop(){assert.sameValue(this,derivedInstance);this.getterCalled=true;return this._prop}\nset prop(val){assert.sameValue(this,derivedInstance);this.setterCalled=true;this._prop=val}}\nclass derived extends base{constructor(){super()} method(){throw \"m\"} get prop(){throw \"g\"} set prop(v){throw \"s\"}\ntest(){this.reset();let spread=[9,0,4];super.method(...spread);super.prop++;this.asserts()}\ntestInEval(){this.reset();eval('super.method(9,0,4);super.prop++;');this.asserts()}\ntestInArrow(){this.reset();(()=>(super.method(9,0,4),super.prop++))();this.asserts()}\nreset(){this._prop=0;this.methodCalled=false;this.setterCalled=false;this.getterCalled=false}\nasserts(){assert.sameValue(this.methodCalled,true); assert.sameValue(this.getterCalled,true);assert.sameValue(this.setterCalled,true);assert.sameValue(this._prop,2)} }\nderivedInstance=new derived(); derivedInstance.test();derivedInstance.testInEval();derivedInstance.testInArrow()" = some false := by kernel_rfl
example : inspect "let derivedInstance;\nclass base {constructor(){} method(a,b,c){assert.sameValue(this,derivedInstance);this.methodCalled=true;assert.sameValue(a,9);assert.sameValue(b,0);assert.sameValue(c,4)}\nget prop(){assert.sameValue(this,derivedInstance);this.getterCalled=true;return this._prop}\nset prop(val){assert.sameValue(this,derivedInstance);this.setterCalled=true;this._prop=val}}\nclass derived extends base{constructor(){super()} method(){throw \"m\"} get prop(){throw \"g\"} set prop(v){throw \"s\"}\ntest(){this.reset();let spread=[9,0,4];super.method(...spread);super.prop++;this.asserts()}\ntestInEval(){this.reset();eval('super.method(9,0,4);super.prop++;');this.asserts()}\ntestInArrow(){this.reset();(()=>(super.method(4,0,9),super.prop++))();this.asserts()}\nreset(){this._prop=0;this.methodCalled=false;this.setterCalled=false;this.getterCalled=false}\nasserts(){assert.sameValue(this.methodCalled,true); assert.sameValue(this.getterCalled,true);assert.sameValue(this.setterCalled,true);assert.sameValue(this._prop,1)} }\nderivedInstance=new derived(); derivedInstance.test();derivedInstance.testInEval();derivedInstance.testInArrow()" = some false := by kernel_rfl

end JsProof.Test262.SmSuperEval.Tests

#print axioms JsProof.Test262.SmSuperEval.lex
#print axioms JsProof.Test262.SmSuperEval.Access
#print axioms JsProof.Test262.SmSuperEval.Args
#print axioms JsProof.Test262.SmSuperEval.Exercise
#print axioms JsProof.Test262.SmSuperEval.Program
#print axioms JsProof.Test262.SmSuperEval.finishLine
#print axioms JsProof.Test262.SmSuperEval.returned
#print axioms JsProof.Test262.SmSuperEval.setter
#print axioms JsProof.Test262.SmSuperEval.getter
#print axioms JsProof.Test262.SmSuperEval.testValue
#print axioms JsProof.Test262.SmSuperEval.setValue
#print axioms JsProof.Test262.SmSuperEval.child
#print axioms JsProof.Test262.SmSuperEval.callGet
#print axioms JsProof.Test262.SmSuperEval.callSet
#print axioms JsProof.Test262.SmSuperEval.callOne
#print axioms JsProof.Test262.SmSuperEval.basic
#print axioms JsProof.Test262.SmSuperEval.three
#print axioms JsProof.Test262.SmSuperEval.firstArg
#print axioms JsProof.Test262.SmSuperEval.inc
#print axioms JsProof.Test262.SmSuperEval.receiver
#print axioms JsProof.Test262.SmSuperEval.mark
#print axioms JsProof.Test262.SmSuperEval.expectArg
#print axioms JsProof.Test262.SmSuperEval.base
#print axioms JsProof.Test262.SmSuperEval.poison
#print axioms JsProof.Test262.SmSuperEval.beginTest
#print axioms JsProof.Test262.SmSuperEval.finishTest
#print axioms JsProof.Test262.SmSuperEval.clear
#print axioms JsProof.Test262.SmSuperEval.marked
#print axioms JsProof.Test262.SmSuperEval.exercise
#print axioms JsProof.Test262.SmSuperEval.parse
#print axioms JsProof.Test262.SmSuperEval.Command
#print axioms JsProof.Test262.SmSuperEval.inner
#print axioms JsProof.Test262.SmSuperEval.decode
#print axioms JsProof.Test262.SmSuperEval.Parsed
#print axioms JsProof.Test262.SmSuperEval.decode_iff
#print axioms JsProof.Test262.SmSuperEval.Body
#print axioms JsProof.Test262.SmSuperEval.text
#print axioms JsProof.Test262.SmSuperEval.site
#print axioms JsProof.Test262.SmSuperEval.compile
#print axioms JsProof.Test262.SmSuperEval.engine
#print axioms JsProof.Test262.SmSuperEval.dynamic
#print axioms JsProof.Test262.SmSuperEval.Evaluated
#print axioms JsProof.Test262.SmSuperEval.evaluated
#print axioms JsProof.Test262.SmSuperEval.unsupported
#print axioms JsProof.Test262.SmSuperEval.Getter.parent0
#print axioms JsProof.Test262.SmSuperEval.Getter.parent1
#print axioms JsProof.Test262.SmSuperEval.Getter.parent2
#print axioms JsProof.Test262.SmSuperEval.Getter.root
#print axioms JsProof.Test262.SmSuperEval.Getter.one
#print axioms JsProof.Test262.SmSuperEval.Getter.parent
#print axioms JsProof.Test262.SmSuperEval.Getter.h0
#print axioms JsProof.Test262.SmSuperEval.Getter.h1
#print axioms JsProof.Test262.SmSuperEval.Getter.h2
#print axioms JsProof.Test262.SmSuperEval.Getter.h3
#print axioms JsProof.Test262.SmSuperEval.Getter.h4
#print axioms JsProof.Test262.SmSuperEval.Getter.home
#print axioms JsProof.Test262.SmSuperEval.Getter.layout
#print axioms JsProof.Test262.SmSuperEval.Getter.ga
#print axioms JsProof.Test262.SmSuperEval.Getter.sa
#print axioms JsProof.Test262.SmSuperEval.Getter.gb
#print axioms JsProof.Test262.SmSuperEval.Getter.sb
#print axioms JsProof.Test262.SmSuperEval.Getter.decl
#print axioms JsProof.Test262.SmSuperEval.Getter.stage1
#print axioms JsProof.Test262.SmSuperEval.Getter.stage2
#print axioms JsProof.Test262.SmSuperEval.Getter.stage3
#print axioms JsProof.Test262.SmSuperEval.Getter.stage4
#print axioms JsProof.Test262.SmSuperEval.Getter.ready
#print axioms JsProof.Test262.SmSuperEval.Getter.before
#print axioms JsProof.Test262.SmSuperEval.Getter.recv
#print axioms JsProof.Test262.SmSuperEval.Getter.prop
#print axioms JsProof.Test262.SmSuperEval.Getter.assigned
#print axioms JsProof.Test262.SmSuperEval.Getter.after
#print axioms JsProof.Test262.SmSuperEval.Getter.Built
#print axioms JsProof.Test262.SmSuperEval.Getter.built
#print axioms JsProof.Test262.SmSuperEval.Getter.owner
#print axioms JsProof.Test262.SmSuperEval.Getter.invoke
#print axioms JsProof.Test262.SmSuperEval.Getter.run
#print axioms JsProof.Test262.SmSuperEval.Getter.calls
#print axioms JsProof.Test262.SmSuperEval.matchValue
#print axioms JsProof.Test262.SmSuperEval.Getter.ReadB
#print axioms JsProof.Test262.SmSuperEval.Getter.SetB
#print axioms JsProof.Test262.SmSuperEval.Getter.readB
#print axioms JsProof.Test262.SmSuperEval.Getter.setB
#print axioms JsProof.Test262.SmSuperEval.Getter.Trace
#print axioms JsProof.Test262.SmSuperEval.Getter.trace
#print axioms JsProof.Test262.SmSuperEval.Getter.check
#print axioms JsProof.Test262.SmSuperEval.Getter.Checks
#print axioms JsProof.Test262.SmSuperEval.Getter.check_iff
#print axioms JsProof.Test262.SmSuperEval.Drive.base0
#print axioms JsProof.Test262.SmSuperEval.Drive.base1
#print axioms JsProof.Test262.SmSuperEval.Drive.base2
#print axioms JsProof.Test262.SmSuperEval.Drive.base3
#print axioms JsProof.Test262.SmSuperEval.Drive.root
#print axioms JsProof.Test262.SmSuperEval.Drive.origin
#print axioms JsProof.Test262.SmSuperEval.Drive.fn1
#print axioms JsProof.Test262.SmSuperEval.Drive.fn2
#print axioms JsProof.Test262.SmSuperEval.Drive.fn3
#print axioms JsProof.Test262.SmSuperEval.Drive.b1
#print axioms JsProof.Test262.SmSuperEval.Drive.b2
#print axioms JsProof.Test262.SmSuperEval.Drive.parent
#print axioms JsProof.Test262.SmSuperEval.Drive.h0
#print axioms JsProof.Test262.SmSuperEval.Drive.h1
#print axioms JsProof.Test262.SmSuperEval.Drive.h2
#print axioms JsProof.Test262.SmSuperEval.Drive.h3
#print axioms JsProof.Test262.SmSuperEval.Drive.layout
#print axioms JsProof.Test262.SmSuperEval.Drive.decl
#print axioms JsProof.Test262.SmSuperEval.Drive.m0
#print axioms JsProof.Test262.SmSuperEval.Drive.d1
#print axioms JsProof.Test262.SmSuperEval.Drive.d2
#print axioms JsProof.Test262.SmSuperEval.Drive.d3
#print axioms JsProof.Test262.SmSuperEval.Drive.h4
#print axioms JsProof.Test262.SmSuperEval.Drive.d4
#print axioms JsProof.Test262.SmSuperEval.Drive.h5
#print axioms JsProof.Test262.SmSuperEval.Drive.d5
#print axioms JsProof.Test262.SmSuperEval.Drive.h6
#print axioms JsProof.Test262.SmSuperEval.Drive.d6
#print axioms JsProof.Test262.SmSuperEval.Drive.h7
#print axioms JsProof.Test262.SmSuperEval.Drive.d7
#print axioms JsProof.Test262.SmSuperEval.Drive.h8
#print axioms JsProof.Test262.SmSuperEval.Drive.d8
#print axioms JsProof.Test262.SmSuperEval.Drive.ready
#print axioms JsProof.Test262.SmSuperEval.Drive.fresh
#print axioms JsProof.Test262.SmSuperEval.Drive.held
#print axioms JsProof.Test262.SmSuperEval.Drive.initial
#print axioms JsProof.Test262.SmSuperEval.Drive.Built
#print axioms JsProof.Test262.SmSuperEval.Drive.built
#print axioms JsProof.Test262.SmSuperEval.Drive.recv
#print axioms JsProof.Test262.SmSuperEval.Drive.owner
#print axioms JsProof.Test262.SmSuperEval.Drive.shape
#print axioms JsProof.Test262.SmSuperEval.Drive.cleared
#print axioms JsProof.Test262.SmSuperEval.Drive.marked
#print axioms JsProof.Test262.SmSuperEval.Drive.read
#print axioms JsProof.Test262.SmSuperEval.Drive.last
#print axioms JsProof.Test262.SmSuperEval.Drive.write
#print axioms JsProof.Test262.SmSuperEval.Drive.reset
#print axioms JsProof.Test262.SmSuperEval.Drive.initial_reset
#print axioms JsProof.Test262.SmSuperEval.Drive.next_reset
#print axioms JsProof.Test262.SmSuperEval.Drive.invokeGet
#print axioms JsProof.Test262.SmSuperEval.Drive.invokeSet
#print axioms JsProof.Test262.SmSuperEval.Drive.calls
#print axioms JsProof.Test262.SmSuperEval.Drive.ops
#print axioms JsProof.Test262.SmSuperEval.Drive.update
#print axioms JsProof.Test262.SmSuperEval.Drive.post
#print axioms JsProof.Test262.SmSuperEval.Drive.Changed
#print axioms JsProof.Test262.SmSuperEval.Drive.changed
#print axioms JsProof.Test262.SmSuperEval.Drive.values
#print axioms JsProof.Test262.SmSuperEval.Drive.invoke
#print axioms JsProof.Test262.SmSuperEval.Drive.inherited
#print axioms JsProof.Test262.SmSuperEval.Drive.invokeBase
#print axioms JsProof.Test262.SmSuperEval.Drive.sequence
#print axioms JsProof.Test262.SmSuperEval.Drive.body
#print axioms JsProof.Test262.SmSuperEval.Drive.onward
#print axioms JsProof.Test262.SmSuperEval.Drive.order
#print axioms JsProof.Test262.SmSuperEval.Drive.Path
#print axioms JsProof.Test262.SmSuperEval.Drive.path
#print axioms JsProof.Test262.SmSuperEval.Drive.input
#print axioms JsProof.Test262.SmSuperEval.Drive.extra
#print axioms JsProof.Test262.SmSuperEval.Drive.world
#print axioms JsProof.Test262.SmSuperEval.Drive.literal
#print axioms JsProof.Test262.SmSuperEval.Drive.method
#print axioms JsProof.Test262.SmSuperEval.Drive.state
#print axioms JsProof.Test262.SmSuperEval.Drive.size
#print axioms JsProof.Test262.SmSuperEval.Drive.move
#print axioms JsProof.Test262.SmSuperEval.Drive.spread
#print axioms JsProof.Test262.SmSuperEval.Drive.iterated
#print axioms JsProof.Test262.SmSuperEval.Drive.start
#print axioms JsProof.Test262.SmSuperEval.Drive.SpreadPath
#print axioms JsProof.Test262.SmSuperEval.Drive.direct
#print axioms JsProof.Test262.SmSuperEval.Drive.Select
#print axioms JsProof.Test262.SmSuperEval.Drive.Got
#print axioms JsProof.Test262.SmSuperEval.Drive.Before
#print axioms JsProof.Test262.SmSuperEval.Drive.Checked
#print axioms JsProof.Test262.SmSuperEval.Drive.checked_iff
#print axioms JsProof.Test262.SmSuperEval.Drive.tail
#print axioms JsProof.Test262.SmSuperEval.Drive.eval
#print axioms JsProof.Test262.SmSuperEval.Drive.ArrowPath
#print axioms JsProof.Test262.SmSuperEval.Drive.Trace
#print axioms JsProof.Test262.SmSuperEval.Drive.check
#print axioms JsProof.Test262.SmSuperEval.Drive.check_iff
#print axioms JsProof.Test262.SmSuperEval.approved
#print axioms JsProof.Test262.SmSuperEval.Runs
#print axioms JsProof.Test262.SmSuperEval.approved_iff
#print axioms JsProof.Test262.SmSuperEval.Pass
#print axioms JsProof.Test262.SmSuperEval.verified
#print axioms JsProof.Test262.SmSuperEval.Pass.replay
