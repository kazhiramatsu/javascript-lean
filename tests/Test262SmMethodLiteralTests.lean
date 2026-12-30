import Test262SmMethodLiteral
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmMethodLiteral.Tests

open JsProof.Values
open JsProof.Test262.Runtime (Tokens)


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def one (f : Reader Slice) (s : String) : Option Bool := do
  let (cs,[]) ← f (← (lex s).toOption) | none
  pure (checkAll [cs])

def many (f : Reader (List Slice)) (s : String) : Option Bool := do
  let (cs,[]) ← f (← (lex s).toOption) | none
  pure (checkAll cs)

def fault (f : Reader Slice) (s : String) : Option Bool := do
  let (cs,[]) ← f (← (lex s).toOption) | none
  pure (checkFault cs wrong)

def loops (f : Reader GeneratedCheck) (s : String) : Option Bool := do
  let (g,[]) ← f (← (lex s).toOption) | none
  pure g.good

def closure (f : Tokens → Option (Slice × Slice × Tokens)) (s : String) : Option Bool := do
  let (x,y,[]) ← f (← (lex s).toOption) | none
  pure (checkAll [x] && checkFault y missing)

example : one (argCase) "b={a(){return false;}};assert.sameValue(b.a(),false);" = some true := by kernel_rfl
example : one (argCase) "b={a(){return 'test';}};assert.sameValue(b.a(),\"test\");" = some true := by kernel_rfl
example : one (argCase) "b={a(){return arguments;}};assert.sameValue(b.a().length,0);" = some true := by kernel_rfl
example : one (argCase) "b={a(c){return arguments;}};assert.sameValue(b.a().length,0);" = some true := by kernel_rfl
example : one (argCase) "b={a(c){return arguments;}};assert.sameValue(b.a('p').length,1);" = some true := by kernel_rfl
example : one (argCase) "b={a(c){return arguments;}};assert.sameValue(b.a('p')[0],'p');" = some true := by kernel_rfl
example : one (argCase) "b={a(c,d){return arguments;}};assert.sameValue(b.a(5,6).length,2);" = some true := by kernel_rfl
example : one (argCase) "b={a(c,d){return arguments;}};assert.sameValue(b.a(5,6)[0],5);" = some true := by kernel_rfl
example : one (argCase) "b={a(c,d){return arguments;}};assert.sameValue(b.a(5,6)[1],6);" = some true := by kernel_rfl
example : one (argCase) "b={a(c,d){return arguments;}};assert.sameValue(b.a(5,6)[1],5);" = some false := by kernel_rfl
example : one (argCase) "b={a(c){return\narguments;}};assert.sameValue(b.a('p').length,1);" = none := by kernel_rfl
example : one (mix) "var c='d'; b={a:0, [c]:true, e(){return 2;}, get f(){return 'f';}, set f(g){this.h='saved';}}\nassert.sameValue(b.a,0); assert.sameValue(b.d,true); assert.sameValue(b.e(),2);\nassert.sameValue(b.f,\"f\"); assert.sameValue(b.h !== 3,true);\nb.f=false; assert.sameValue(b.h,'saved');" = some true := by kernel_rfl
example : one (mix) "var c='d'; b={a:0, [c]:true, e(){return 2;}, get f(){return 'f';}, set f(g){this.h='lost';}}\nassert.sameValue(b.a,0); assert.sameValue(b.d,true); assert.sameValue(b.e(),2);\nassert.sameValue(b.f,\"f\"); assert.sameValue(b.h !== 3,true);\nb.f=false; assert.sameValue(b.h,'saved');" = some false := by kernel_rfl
example : one (computed) "var i=0; var a={foo0:function(){return \"a\";},[\"foo\" + ++i](){return 7;},['foo' + ++i](){return 2;},\n['foo' + ++i](){return 8;},foo4(){return false;}};\nassert.sameValue(a.foo0(),\"a\"); assert.sameValue(a.foo1(),7);assert.sameValue(a.foo2(),2);\nassert.sameValue(a.foo3(),8);assert.sameValue(a.foo4(),false);" = some true := by kernel_rfl
example : one (computed) "var i=0; var a={foo0:function(){return \"a\";},[\"foo\" + i++](){return 7;},['foo' + ++i](){return 2;},\n['foo' + ++i](){return 8;},foo4(){return false;}};\nassert.sameValue(a.foo0(),\"a\"); assert.sameValue(a.foo1(),7);assert.sameValue(a.foo2(),2);\nassert.sameValue(a.foo3(),8);assert.sameValue(a.foo4(),false);" = none := by kernel_rfl
example : one (symbols) "var unique_sym=Symbol('1'), registered_sym=Symbol.for('2');\na={[unique_sym](){return 17;},[registered_sym](){return 23;}};\nassert.sameValue(a[unique_sym](),17);assert.sameValue(a[registered_sym](),23);" = some true := by kernel_rfl
example : one (metadata) "a={b(){return 0;}};b=Object.getOwnPropertyDescriptor(a,'b');\nassert.sameValue(b.configurable,true);assert.sameValue(b.enumerable,true);\nassert.sameValue(b.writable,true);assert.sameValue(b.value(),0);\nassert.sameValue(a.b.prototype,undefined);assert.sameValue(a.b.hasOwnProperty('prototype'),false);" = some true := by kernel_rfl
example : one (metadata) "a={b(){return 0;}};b=Object.getOwnPropertyDescriptor(a,'b');\nassert.sameValue(b.configurable,true);assert.sameValue(b.enumerable,false);\nassert.sameValue(b.writable,true);assert.sameValue(b.value(),0);\nassert.sameValue(a.b.prototype,undefined);assert.sameValue(a.b.hasOwnProperty('prototype'),false);" = some false := by kernel_rfl
example : loops (dynamic) "var code='({';\nfor(i=0;i<6;i++) code+=\"['foo' + \" + i + \"]() {return 'ok';}, \";\ncode+=\"['bar']() {return 'all ok'}});\";\nvar obj=eval(code);\nfor(i=0;i<6;i++)assert.sameValue(obj['foo'+i](),'ok');\nassert.sameValue(obj['bar'](),'all ok');" = some true := by kernel_rfl
example : loops (dynamic) "var code='({';\nfor(i=0;i<1000;i++) code+=\"['foo' + \" + i + \"]() {return 'ok';}, \";\ncode+=\"['bar']() {return 'all ok'}});\";\nvar obj=eval(code);\nfor(i=0;i<1000;i++)assert.sameValue(obj['foo'+i](),'ok');\nassert.sameValue(obj['bar'](),'all ok');" = some true := by kernel_rfl
example : loops (dynamic) "var code='({';\nfor(i=0;i<8;i++) code+=\"['foo' + \" + i + \"]() {return 'ok';}, \";\ncode+=\"['bar']() {return 'all ok'}});\";\nvar obj=eval(code);\nfor(i=0;i<6;i++)assert.sameValue(obj['foo'+i](),'ok');\nassert.sameValue(obj['bar'](),'all ok');" = none := by kernel_rfl
example : loops (dynamic) "var code='({';\nfor(i=0;i<6;i++) code+=\"['foo' + \" + i + \"]() {return 'no';}, \";\ncode+=\"['bar']() {return 'all ok'}});\";\nvar obj=eval(code);\nfor(i=0;i<6;i++)assert.sameValue(obj['foo'+i](),'ok');\nassert.sameValue(obj['bar'](),'all ok');" = none := by kernel_rfl
example : loops (dynamic) "var code='({';\nfor(i=0;i<6;i++) code+=\"['foo' + \" + i + \"]() {return 'ok';}, \";\ncode+=\"['bar']() {return 'all ok'}});\";\nvar obj=eval(code);\nfor(i=0;i<6;i++)assert.sameValue(obj['foo'+i](),'bad');\nassert.sameValue(obj['bar'](),'all ok');" = some false := by kernel_rfl
example : one (invokeObject) "var obj={a:true,meth(){return this.a;}};\nassert.sameValue(obj.meth(),true);var obj2=Object.create(obj);assert.sameValue(obj2.meth(),true);" = some true := by kernel_rfl
example : one (callObject) "var obj={a(){return 'abc';}};assert.sameValue(obj.a.call(),'abc');" = some true := by kernel_rfl
example : one (triple true) "var obj={meth:1,meth(){return 8;},meth(){return 9;}};\nassert.sameValue(obj.meth(),9);" = some true := by kernel_rfl
example : one (triple true) "var obj={meth:1,meth(){return 8;},meth(){return 9;}};\nassert.sameValue(obj.meth(),8);" = some false := by kernel_rfl
example : fault (triple false) "var obj={meth(){return 4;},meth(){return 0;},meth:17};\nassert.sameValue(obj.meth,17);assert.throws(TypeError,function(){obj.meth();});" = some true := by kernel_rfl
example : one (strictCall false) "a={b(c){'use strict';return c;}};assert.sameValue(a.b(6),6);" = some true := by kernel_rfl
example : one (strictCall true) "a={['b'](c){\"use strict\";return c;}};assert.sameValue(a.b(7),7);" = some true := by kernel_rfl
example : one (strictCall true) "a={['b'](c){\"use\\x20strict\";return c;}};assert.sameValue(a.b(7),7);" = none := by kernel_rfl
example : many (reserved "a") "a={static(){return \"u\";}};assert.sameValue(a.static(),\"u\");\na={get static(){return 5;}};assert.sameValue(a.static,5);\na={set static(x){assert.sameValue(x,true);}};a.static=true;" = some true := by kernel_rfl
example : many (reserved "a") "a={static(){return \"u\";}};assert.sameValue(a.static(),\"u\");\na={get static(){return 5;}};assert.sameValue(a.static,5);\na={set static(x){assert.sameValue(x,true);}};a.static=false;" = some false := by kernel_rfl
example : closure (closing) "assert.sameValue(({method(){}}).method.name,'method');assert.throws(ReferenceError,function(){({method(){method()}}).method()});" = some true := by kernel_rfl
example : closure (closing) "assert.sameValue(({method(){}}).method.name,'method');assert.throws(ReferenceError,function(){({method(){other()}}).method()});" = none := by kernel_rfl



end JsProof.Test262.SmMethodLiteral.Tests

#print axioms JsProof.Test262.SmMethodLiteral.Generated.stem
#print axioms JsProof.Test262.SmMethodLiteral.Generated.label
#print axioms JsProof.Test262.SmMethodLiteral.Generated.name
#print axioms JsProof.Test262.SmMethodLiteral.Generated.finalName
#print axioms JsProof.Test262.SmMethodLiteral.Generated.render
#print axioms JsProof.Test262.SmMethodLiteral.Generated.decimal
#print axioms JsProof.Test262.SmMethodLiteral.Generated.distinct
#print axioms JsProof.Test262.SmMethodLiteral.Generated.final_distinct
#print axioms JsProof.Test262.SmMethodLiteral.Generated.literalStart
#print axioms JsProof.Test262.SmMethodLiteral.Generated.left
#print axioms JsProof.Test262.SmMethodLiteral.Generated.right
#print axioms JsProof.Test262.SmMethodLiteral.Generated.tail
#print axioms JsProof.Test262.SmMethodLiteral.Generated.append
#print axioms JsProof.Test262.SmMethodLiteral.Generated.code
#print axioms JsProof.Test262.SmMethodLiteral.Generated.Emit
#print axioms JsProof.Test262.SmMethodLiteral.Generated.Fragments
#print axioms JsProof.Test262.SmMethodLiteral.Generated.literal
#print axioms JsProof.Test262.SmMethodLiteral.Generated.Literal
#print axioms JsProof.Test262.SmMethodLiteral.Generated.formed
#print axioms JsProof.Test262.SmMethodLiteral.Generated.rounds
#print axioms JsProof.Test262.SmMethodLiteral.Generated.emitted
#print axioms JsProof.Test262.SmMethodLiteral.Generated.base
#print axioms JsProof.Test262.SmMethodLiteral.Generated.cell
#print axioms JsProof.Test262.SmMethodLiteral.Generated.table
#print axioms JsProof.Test262.SmMethodLiteral.Generated.indexed
#print axioms JsProof.Test262.SmMethodLiteral.Generated.free
#print axioms JsProof.Test262.SmMethodLiteral.Generated.finishTable
#print axioms JsProof.Test262.SmMethodLiteral.Generated.applied
#print axioms JsProof.Test262.SmMethodLiteral.Generated.last
#print axioms JsProof.Test262.SmMethodLiteral.Generated.closure
#print axioms JsProof.Test262.SmMethodLiteral.Generated.extend
#print axioms JsProof.Test262.SmMethodLiteral.Generated.heap
#print axioms JsProof.Test262.SmMethodLiteral.Generated.evaluated
#print axioms JsProof.Test262.SmMethodLiteral.Generated.size
#print axioms JsProof.Test262.SmMethodLiteral.Generated.target
#print axioms JsProof.Test262.SmMethodLiteral.Generated.fresh
#print axioms JsProof.Test262.SmMethodLiteral.Generated.present
#print axioms JsProof.Test262.SmMethodLiteral.Generated.Defines
#print axioms JsProof.Test262.SmMethodLiteral.Generated.defines
#print axioms JsProof.Test262.SmMethodLiteral.Generated.final_defined
#print axioms JsProof.Test262.SmMethodLiteral.Generated.answer
#print axioms JsProof.Test262.SmMethodLiteral.Generated.ops
#print axioms JsProof.Test262.SmMethodLiteral.Generated.Called
#print axioms JsProof.Test262.SmMethodLiteral.Generated.call
#print axioms JsProof.Test262.SmMethodLiteral.Generated.member
#print axioms JsProof.Test262.SmMethodLiteral.Generated.closing
#print axioms JsProof.Test262.SmMethodLiteral.Generated.Check
#print axioms JsProof.Test262.SmMethodLiteral.Generated.Executed
#print axioms JsProof.Test262.SmMethodLiteral.Generated.executed
#print axioms JsProof.Test262.SmMethodLiteral.basis
#print axioms JsProof.Test262.SmMethodLiteral.Body
#print axioms JsProof.Test262.SmMethodLiteral.Form
#print axioms JsProof.Test262.SmMethodLiteral.Body.length
#print axioms JsProof.Test262.SmMethodLiteral.Form.title
#print axioms JsProof.Test262.SmMethodLiteral.Form.request
#print axioms JsProof.Test262.SmMethodLiteral.Form.allocate
#print axioms JsProof.Test262.SmMethodLiteral.Form.fresh
#print axioms JsProof.Test262.SmMethodLiteral.home
#print axioms JsProof.Test262.SmMethodLiteral.State
#print axioms JsProof.Test262.SmMethodLiteral.start
#print axioms JsProof.Test262.SmMethodLiteral.Definition
#print axioms JsProof.Test262.SmMethodLiteral.prepare
#print axioms JsProof.Test262.SmMethodLiteral.install
#print axioms JsProof.Test262.SmMethodLiteral.Installed
#print axioms JsProof.Test262.SmMethodLiteral.install_iff
#print axioms JsProof.Test262.SmMethodLiteral.snapshot
#print axioms JsProof.Test262.SmMethodLiteral.visible
#print axioms JsProof.Test262.SmMethodLiteral.lookup
#print axioms JsProof.Test262.SmMethodLiteral.run
#print axioms JsProof.Test262.SmMethodLiteral.dispatch
#print axioms JsProof.Test262.SmMethodLiteral.hooks
#print axioms JsProof.Test262.SmMethodLiteral.ops
#print axioms JsProof.Test262.SmMethodLiteral.forwarded
#print axioms JsProof.Test262.SmMethodLiteral.Site
#print axioms JsProof.Test262.SmMethodLiteral.site
#print axioms JsProof.Test262.SmMethodLiteral.Query
#print axioms JsProof.Test262.SmMethodLiteral.inspect
#print axioms JsProof.Test262.SmMethodLiteral.Inspected
#print axioms JsProof.Test262.SmMethodLiteral.inspect_iff
#print axioms JsProof.Test262.SmMethodLiteral.check
#print axioms JsProof.Test262.SmMethodLiteral.Inspects
#print axioms JsProof.Test262.SmMethodLiteral.check_iff
#print axioms JsProof.Test262.SmMethodLiteral.update
#print axioms JsProof.Test262.SmMethodLiteral.Assigned
#print axioms JsProof.Test262.SmMethodLiteral.update_iff
#print axioms JsProof.Test262.SmMethodLiteral.extend
#print axioms JsProof.Test262.SmMethodLiteral.descriptor
#print axioms JsProof.Test262.SmMethodLiteral.Materialized
#print axioms JsProof.Test262.SmMethodLiteral.descriptor_iff
#print axioms JsProof.Test262.SmMethodLiteral.child
#print axioms JsProof.Test262.SmMethodLiteral.allocated
#print axioms JsProof.Test262.SmMethodLiteral.Command
#print axioms JsProof.Test262.SmMethodLiteral.Slice
#print axioms JsProof.Test262.SmMethodLiteral.step
#print axioms JsProof.Test262.SmMethodLiteral.Effect
#print axioms JsProof.Test262.SmMethodLiteral.step_iff
#print axioms JsProof.Test262.SmMethodLiteral.execute
#print axioms JsProof.Test262.SmMethodLiteral.Steps
#print axioms JsProof.Test262.SmMethodLiteral.execute_iff
#print axioms JsProof.Test262.SmMethodLiteral.checkAll
#print axioms JsProof.Test262.SmMethodLiteral.All
#print axioms JsProof.Test262.SmMethodLiteral.all_iff
#print axioms JsProof.Test262.SmMethodLiteral.scopeNames
#print axioms JsProof.Test262.SmMethodLiteral.scope
#print axioms JsProof.Test262.SmMethodLiteral.env
#print axioms JsProof.Test262.SmMethodLiteral.Absent
#print axioms JsProof.Test262.SmMethodLiteral.absent
#print axioms JsProof.Test262.SmMethodLiteral.wrong
#print axioms JsProof.Test262.SmMethodLiteral.Wrong
#print axioms JsProof.Test262.SmMethodLiteral.wrong_iff
#print axioms JsProof.Test262.SmMethodLiteral.missing
#print axioms JsProof.Test262.SmMethodLiteral.Missing
#print axioms JsProof.Test262.SmMethodLiteral.missing_iff
#print axioms JsProof.Test262.SmMethodLiteral.checkFault
#print axioms JsProof.Test262.SmMethodLiteral.fault_iff
#print axioms JsProof.Test262.SmMethodLiteral.neToken
#print axioms JsProof.Test262.SmMethodLiteral.piece
#print axioms JsProof.Test262.SmMethodLiteral.scheme
#print axioms JsProof.Test262.SmMethodLiteral.lex
#print axioms JsProof.Test262.SmMethodLiteral.Reader
#print axioms JsProof.Test262.SmMethodLiteral.literal
#print axioms JsProof.Test262.SmMethodLiteral.expectation
#print axioms JsProof.Test262.SmMethodLiteral.parameters
#print axioms JsProof.Test262.SmMethodLiteral.arguments
#print axioms JsProof.Test262.SmMethodLiteral.selection
#print axioms JsProof.Test262.SmMethodLiteral.define
#print axioms JsProof.Test262.SmMethodLiteral.argCase
#print axioms JsProof.Test262.SmMethodLiteral.argCases
#print axioms JsProof.Test262.SmMethodLiteral.returns
#print axioms JsProof.Test262.SmMethodLiteral.test
#print axioms JsProof.Test262.SmMethodLiteral.mix
#print axioms JsProof.Test262.SmMethodLiteral.unique
#print axioms JsProof.Test262.SmMethodLiteral.registered
#print axioms JsProof.Test262.SmMethodLiteral.distinctSymbols
#print axioms JsProof.Test262.SmMethodLiteral.Increment
#print axioms JsProof.Test262.SmMethodLiteral.first
#print axioms JsProof.Test262.SmMethodLiteral.second
#print axioms JsProof.Test262.SmMethodLiteral.third
#print axioms JsProof.Test262.SmMethodLiteral.nextMethod
#print axioms JsProof.Test262.SmMethodLiteral.computed
#print axioms JsProof.Test262.SmMethodLiteral.uniqueKey
#print axioms JsProof.Test262.SmMethodLiteral.registeredKey
#print axioms JsProof.Test262.SmMethodLiteral.symbols
#print axioms JsProof.Test262.SmMethodLiteral.desc
#print axioms JsProof.Test262.SmMethodLiteral.metadata
#print axioms JsProof.Test262.SmMethodLiteral.GeneratedCheck
#print axioms JsProof.Test262.SmMethodLiteral.header
#print axioms JsProof.Test262.SmMethodLiteral.dynamic
#print axioms JsProof.Test262.SmMethodLiteral.invokeObject
#print axioms JsProof.Test262.SmMethodLiteral.callObject
#print axioms JsProof.Test262.SmMethodLiteral.triple
#print axioms JsProof.Test262.SmMethodLiteral.strictCall
#print axioms JsProof.Test262.SmMethodLiteral.reserved
#print axioms JsProof.Test262.SmMethodLiteral.closing
#print axioms JsProof.Test262.SmMethodLiteral.Program
#print axioms JsProof.Test262.SmMethodLiteral.parse
#print axioms JsProof.Test262.SmMethodLiteral.GeneratedCheck.good
#print axioms JsProof.Test262.SmMethodLiteral.Reads
#print axioms JsProof.Test262.SmMethodLiteral.reads_iff
#print axioms JsProof.Test262.SmMethodLiteral.approved
#print axioms JsProof.Test262.SmMethodLiteral.Runs
#print axioms JsProof.Test262.SmMethodLiteral.approved_iff
#print axioms JsProof.Test262.SmMethodLiteral.Pass
#print axioms JsProof.Test262.SmMethodLiteral.verified
#print axioms JsProof.Test262.SmMethodLiteral.Pass.replay
#print axioms JsProof.Test262.SmMethodLiteral.Pass.observed
