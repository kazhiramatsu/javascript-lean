import Test262Computed
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.WithComputed.orBits_spec
#print axioms JsProof.Test262.Classes.WithComputed.orBits_range
#print axioms JsProof.Test262.Classes.WithComputed.lexAll
#print axioms JsProof.Test262.Classes.WithComputed.parse
#print axioms JsProof.Test262.Classes.WithComputed.Prim.datum
#print axioms JsProof.Test262.Classes.WithComputed.Global.read
#print axioms JsProof.Test262.Classes.WithComputed.Operand.eval
#print axioms JsProof.Test262.Classes.WithComputed.Binary.result
#print axioms JsProof.Test262.Classes.WithComputed.Binary.holds
#print axioms JsProof.Test262.Classes.WithComputed.Logic.takeRight
#print axioms JsProof.Test262.Classes.WithComputed.Expression.eval
#print axioms JsProof.Test262.Classes.WithComputed.calculate
#print axioms JsProof.Test262.Classes.WithComputed.calculate_exact
#print axioms JsProof.Test262.Classes.WithComputed.division_exact
#print axioms JsProof.Test262.Classes.WithComputed.short_assignment_skips
#print axioms JsProof.Test262.Classes.WithComputed.short_assignment_puts
#print axioms JsProof.Test262.Classes.WithComputed.conditional_skips
#print axioms JsProof.Test262.Classes.WithComputed.Prim.string
#print axioms JsProof.Test262.Classes.WithComputed.safeKey
#print axioms JsProof.Test262.Classes.WithComputed.keyOf
#print axioms JsProof.Test262.Classes.WithComputed.referenceKey
#print axioms JsProof.Test262.Classes.WithComputed.explicit_string
#print axioms JsProof.Test262.Classes.WithComputed.calls
#print axioms JsProof.Test262.Classes.WithComputed.constant_call
#print axioms JsProof.Test262.Classes.WithComputed.complementary
#print axioms JsProof.Test262.Classes.WithComputed.own_field
#print axioms JsProof.Test262.Classes.WithComputed.getter_result
#print axioms JsProof.Test262.Classes.WithComputed.setter_result
#print axioms JsProof.Test262.Classes.WithComputed.start
#print axioms JsProof.Test262.Classes.WithComputed.Stage.add
#print axioms JsProof.Test262.Classes.WithComputed.Stage.step
#print axioms JsProof.Test262.Classes.WithComputed.collect
#print axioms JsProof.Test262.Classes.WithComputed.NameTrace
#print axioms JsProof.Test262.Classes.WithComputed.NameTrace.length
#print axioms JsProof.Test262.Classes.WithComputed.step_key
#print axioms JsProof.Test262.Classes.WithComputed.source_order
#print axioms JsProof.Test262.Classes.WithComputed.queued
#print axioms JsProof.Test262.Classes.WithComputed.fields
#print axioms JsProof.Test262.Classes.WithComputed.fields_append
#print axioms JsProof.Test262.Classes.WithComputed.Stage.finish
#print axioms JsProof.Test262.Classes.WithComputed.before_construction
#print axioms JsProof.Test262.Classes.WithComputed.Program.prepare
#print axioms JsProof.Test262.Classes.WithComputed.applyAccess
#print axioms JsProof.Test262.Classes.WithComputed.observe
#print axioms JsProof.Test262.Classes.WithComputed.explicit_key_same
#print axioms JsProof.Test262.Classes.WithComputed.Completes
#print axioms JsProof.Test262.Classes.WithComputed.steps
#print axioms JsProof.Test262.Classes.WithComputed.steps_iff
#print axioms JsProof.Test262.Classes.WithComputed.Completes.first
#print axioms JsProof.Test262.Classes.WithComputed.Completes.append
#print axioms JsProof.Test262.Classes.WithComputed.Completes.at_assertion
#print axioms JsProof.Test262.Classes.WithComputed.Prepared
#print axioms JsProof.Test262.Classes.WithComputed.prepared_iff
#print axioms JsProof.Test262.Classes.WithComputed.Program.run
#print axioms JsProof.Test262.Classes.WithComputed.Program.check
#print axioms JsProof.Test262.Classes.WithComputed.Program.success
#print axioms JsProof.Test262.Classes.WithComputed.Program.check_iff
#print axioms JsProof.Test262.Classes.WithComputed.Pass
#print axioms JsProof.Test262.Classes.WithComputed.pass
#print axioms JsProof.Test262.Classes.WithComputed.escaped_never_keyword
#print axioms JsProof.Test262.Classes.WithComputed.escaped_property
#print axioms JsProof.Test262.Classes.WithComputed.FunctionSource.take_source
#print axioms JsProof.Test262.Classes.WithComputed.FunctionSource.exact_spelling
#print axioms JsProof.Test262.Classes.WithComputed.source_key
#print axioms JsProof.Test262.Classes.WithComputed.generator_key
#print axioms JsProof.Test262.Classes.WithComputed.Radix.positional
#print axioms JsProof.Test262.Classes.WithComputed.outside_builtin
#print axioms JsProof.Test262.Classes.WithComputed.capturing_set
#print axioms JsProof.Test262.Classes.WithComputed.no_instance
#print axioms JsProof.Test262.Classes.WithComputed.prototype_receiver
#print axioms JsProof.Test262.Classes.WithComputed.sample
#print axioms JsProof.Test262.Classes.WithComputed.after_write
#print axioms JsProof.Test262.Classes.WithComputed.read_saved
#print axioms JsProof.Test262.Classes.WithComputed.sample_written

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

-- Successful definitions and assertions.
example : accepted "let x=0; class A{ [x+=1](){return 10;} static [x+=1]=20; [x+=1]=()=>{return 30;}; get [x+=1](){return 40;} set [4](v){return 0;} }; let a=new A(); assert.sameValue(x,4); assert.sameValue(a[1](),10); assert.sameValue(A['2'],20); assert.sameValue(a[String(3)](),30); assert.sameValue(a[4]=99,99); assert.sameValue(a[4],40);" = true := by kernel_rfl
example : accepted "let x=8; let o={ [x|=1]:3, [x+=1]:4 }; assert.sameValue(x,10); assert.sameValue(o[x-=1],3); assert.sameValue(o[String(x+=1)],4); assert.sameValue(x,10);" = true := by kernel_rfl
example : accepted "let y=null; let Q=class { static get [y??=2](){return 5;} static set [y](v){return 8;} };let q=new Q();assert.sameValue(Q['2']=7,7);assert.sameValue(Q[y],5);assert.sameValue(y,2);" = true := by kernel_rfl
example : accepted "let i=0; let t={ [i&&=9]:false, [i||=1]:'yes' };assert.sameValue(t[0],false);assert.sameValue(i,1);assert.sameValue(t[i],'yes');" = true := by kernel_rfl
example : accepted "let b=0; let o={ [b??2]:0, [true?1:2]:1, [false?1:2]:2 }; assert.sameValue(o[0],0);assert.sameValue(o[1],1);assert.sameValue(o[2],2);" = true := by kernel_rfl
example : accepted "let r=0;let o={ [r=1]:2 };assert.sameValue(o[r],2);assert.sameValue(o[r]=3,3);assert.sameValue(o[1],3);" = true := by kernel_rfl
example : accepted "function f(){} let t={ [f()]:1, [null]:2 }; assert.sameValue(t[String(undefined)],1);assert.sameValue(t['null'],2);" = true := by kernel_rfl
example : accepted "let o={set ['x'](p){return null;},get ['x'](){return 12;}};assert.sameValue(o['x']=8,8);assert.sameValue(o['x'],12);" = true := by kernel_rfl
example : accepted "let p={ [0]:false, ['0']:true };assert.sameValue(p[0],true);" = true := by kernel_rfl
example : accepted "class A { [4](){return 1;} [4]=5; };let a=new A();assert.sameValue(a[4],5);" = true := by kernel_rfl
example : accepted "class A { static [1]=3;static [1](){return 5;} };let a=new A();assert.sameValue(A[1],3);" = true := by kernel_rfl
example : accepted "let a={ [1_0]:3,[2_0]:6 };assert.sameValue(a[1.e1],3);assert.sameValue(a[40/2],6);" = true := by kernel_rfl
example : accepted "let z=2147483646;let a={ [z|=1]:4 };assert.sameValue(z,2147483647);assert.sameValue(a[2147483647],4);" = true := by kernel_rfl
example : accepted "var obj=({br\\u0065ak:7});assert.sameValue(obj['break'],7,'exists');" = true := by kernel_rfl
example : accepted "var C=class { st\\u0061tic(){return 42;} }\nvar obj=new C();assert.sameValue(obj['static'](),42);" = true := by kernel_rfl
example : accepted "var obj=({get:8,set:1,static:2,\\u{64}efault:3});assert.sameValue(obj['get'],8);assert.sameValue(obj['default'],3);" = true := by kernel_rfl
example : accepted "var obj={get get(){return 2;},set get(x){return 5;}};assert.sameValue(obj['get'],2);assert.sameValue(obj['get']=3,3);" = true := by kernel_rfl
example : accepted "class C { static static(){return 2;} get(){return 4;} } var c = new C();assert.sameValue(C['static'](),2);assert.sameValue(c['get'](),4);" = true := by kernel_rfl
example : accepted "let o={ [() => { }]:1,[()=>{}]:2 };assert.sameValue(o[()=>{}],2);assert.sameValue(o['() => { }'],1);" = true := by kernel_rfl
example : accepted "let o={ [function () { }]:1,[function(){}]:2 };assert.sameValue(o[String(function() {})],undefined);assert.sameValue(o['function () { }'],1);" = true := by kernel_rfl
example : accepted "let o={ [function\n() { }]:1 };assert.sameValue(o['function\\n() { }'],1);" = true := by kernel_rfl
example : accepted "function * g() {return 9;} let o = {[g()]:2};assert.sameValue(o['[object Generator]'],2);assert.sameValue(o[String(g())],2);" = true := by kernel_rfl
example : accepted "function * g(){return false;} let o={[g()]:1, [g()]:0};assert.sameValue(o[g()],0);" = true := by kernel_rfl
example : accepted "var outerValue; var obj={ set x(param){outerValue=param;}, get x(){return false;} }; assert.sameValue(outerValue,undefined);obj['x']=3;assert.sameValue(outerValue,3);assert.sameValue(obj['x'],false);" = true := by kernel_rfl
example : accepted "var outerValue; class C{get 0xF(){return true;} set 0b1111(v){outerValue=v;}} assert.sameValue(C.prototype['15'],true);C.prototype[0o17]='z';assert.sameValue(outerValue,'z');" = true := by kernel_rfl
example : accepted "var lastSeen; var C=class{ static set 'key'(a){lastSeen=a;} set 'key'(b){lastSeen=b;} };let c=new C();assert.sameValue(C['key']='first','first');assert.sameValue(lastSeen,'first');c['key']='second';assert.sameValue(lastSeen,'second');" = true := by kernel_rfl
example : accepted "var lastSeen;class C{ set x(a){lastSeen=a;} x=0; };let c=new C();c['x']=1;assert.sameValue(lastSeen,undefined);assert.sameValue(c['x'],1);C.prototype['x']=3;assert.sameValue(lastSeen,3);" = true := by kernel_rfl
example : accepted "var lastSeen;class B{set x(v){lastSeen=v;} static get x(){return 1;} }assert.sameValue(B['x'],1);B.prototype['x']=false;assert.sameValue(lastSeen,false);" = true := by kernel_rfl
example : accepted "var resultSet;let a={get 'β'(){return 2;},set [\"\\u03b2\"](v){resultSet=v;}};assert.sameValue(a['β'],2);a['β']='done';assert.sameValue(resultSet,'done');" = true := by kernel_rfl
example : accepted "let a={ 0xA:1, 0O10:2, 0b11:3, 1e+3:4 };assert.sameValue(a['10'],1);assert.sameValue(a['8'],2);assert.sameValue(a['3'],3);assert.sameValue(a['1000'],4);" = true := by kernel_rfl
example : accepted "let a={ 0X7fffffff:1, 0b1:2, 0o1:3 };assert.sameValue(a[2147483647],1);assert.sameValue(a[1],3);" = true := by kernel_rfl
example : accepted "class C{static get 'doubleQuote'(){return 4;} get '\\ud800'(){return 5;}}assert.sameValue(C['doubleQuote'],4);assert.sameValue(C.prototype['\\ud800'],5);" = true := by kernel_rfl
example : accepted "var outSet;var obj={ set '😀'(p){outSet=p;} };obj['\\ud83d\\ude00']=null;assert.sameValue(outSet,null);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "let x=0;let a={ [x+=1]:1 };assert.sameValue(x,0);" = false := by kernel_rfl
example : accepted "let a={ [1]:'1' };assert.sameValue(a[1],1);" = false := by kernel_rfl
example : accepted "let a={ [1]:1 };assert.sameValue(a[1],9);assert.sameValue(a[1],1);" = false := by kernel_rfl
example : accepted "let a={ [1]:1 };assert.sameValue(a[1],1);assert.sameValue(a[1],9);" = false := by kernel_rfl
example : accepted "class C { static [1]=1; };let c=new C();assert.sameValue(c[1],1);" = false := by kernel_rfl
example : accepted "class C { get [1](){return 1;} set [1](v){return 8;} };let c=new C();assert.sameValue(c[1]=4,8);" = false := by kernel_rfl
example : accepted "class C { [1](){return 2;} };let c=new C();assert.sameValue(c[1],2);" = false := by kernel_rfl
example : accepted "class C { [1]=2; };let c=new C();assert.sameValue(c[1](),2);" = false := by kernel_rfl
example : accepted "let x=0;let a={ [x&&=1]:1 };assert.sameValue(x,1);" = false := by kernel_rfl
example : accepted "var obj={br\\u0065ak:7};assert.sameValue(obj['break'],8);" = false := by kernel_rfl
example : accepted "var obj={br\\u0065ak:7};assert.sameValue(obj['brake'],7);" = false := by kernel_rfl
example : accepted "let o={ [() => { }]:1 };assert.sameValue(o[()=>{}],1);" = false := by kernel_rfl
example : accepted "let o={ [function () { }]:1 };assert.sameValue(o[String(function() {})],1);" = false := by kernel_rfl
example : accepted "function * g() {return 9;} let o = {[g()]:2};assert.sameValue(o[9],2);" = false := by kernel_rfl
example : accepted "var outerValue;let o={set a(x){outerValue=x;}};o['a']=1;assert.sameValue(outerValue,2);" = false := by kernel_rfl
example : accepted "var outerValue;let o={set a(x){outerValue=x;}};o['b']=1;assert.sameValue(outerValue,1);" = false := by kernel_rfl
example : accepted "var outerValue;let o={set a(x){outerValue=x;}};o['a']=1;assert.sameValue(outerValue,1);o['a']=2;assert.sameValue(outerValue,1);" = false := by kernel_rfl
example : accepted "var outerValue;class C{set x(x){outerValue=x;} x=1;};let c=new C();c['x']=2;assert.sameValue(outerValue,2);" = false := by kernel_rfl
example : accepted "class C{static get x(){return 1;}}assert.sameValue(C.prototype['x'],1);" = false := by kernel_rfl
example : accepted "var tailSet;class C{static set x(x){tailSet=x;}}assert.sameValue(C['x']=1,undefined);" = false := by kernel_rfl
example : accepted "let o={0x10:2};assert.sameValue(o[10],2);" = false := by kernel_rfl
example : accepted "var stringSet;let o={get a(){return 1;},set a(v){return 7;}};o['a']=2;assert.sameValue(stringSet,2);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "let o={ [1]:1 };" = false := by kernel_rfl
example : accepted "let o={ [1]:1 };assert.sameValue(o[1],1);trailing();" = false := by kernel_rfl
example : accepted "let o={ [1]:1 };assert.sameValue(o[1],1);let x=2;" = false := by kernel_rfl
example : accepted "let a={ [01]:0 };assert.sameValue(a[1],0);" = false := by kernel_rfl
example : accepted "let a={ [1__0]:0 };assert.sameValue(a[10],0);" = false := by kernel_rfl
example : accepted "let a={ [1_]:0 };assert.sameValue(a[1],0);" = false := by kernel_rfl
example : accepted "let a={ [0_1]:0 };assert.sameValue(a[1],0);" = false := by kernel_rfl
example : accepted "let a={ [2147483648]:1 };assert.sameValue(a[2147483648],1);" = false := by kernel_rfl
example : accepted "let a={ [2147483647+1]:2 };assert.sameValue(a[1],undefined);" = false := by kernel_rfl
example : accepted "let a={ [1/2]:2 };assert.sameValue(a[1],undefined);" = false := by kernel_rfl
example : accepted "let a={ [1/0]:2 };assert.sameValue(a[1],undefined);" = false := by kernel_rfl
example : accepted "let a={ [1-2]:2 };assert.sameValue(a[1],undefined);" = false := by kernel_rfl
example : accepted "let a={ [1+2*3]:2 };assert.sameValue(a[7],2);" = false := by kernel_rfl
example : accepted "let a={ [true??false||0]:1 };assert.sameValue(a[true],1);" = false := by kernel_rfl
example : accepted "let a={ [1](){return\n2;} };assert.sameValue(a[1](),2);" = false := by kernel_rfl
example : accepted "let a={ [1]:()\n=>{return 1;} };assert.sameValue(a[1](),1);" = false := by kernel_rfl
example : accepted "let a={ ['__proto__']:1 };assert.sameValue(a['__proto__'],1);" = false := by kernel_rfl
example : accepted "let x=2;let x={ [x]:2 };assert.sameValue(x[2],2);" = false := by kernel_rfl
example : accepted "let String=1;let a={ [1]:1 };assert.sameValue(a[String(1)],1);" = false := by kernel_rfl
example : accepted "let assert=1;let a={ [1]:1 };assert.sameValue(a[1],1);" = false := by kernel_rfl
example : accepted "let a={ [1]:1 };assert.sameValue(b[1],1);" = false := by kernel_rfl
example : accepted "let C=class{[1]=1;};let c=new D();assert.sameValue(c[1],1);" = false := by kernel_rfl
example : accepted "let a={ [1]:1 };assert.sameValue(a['constructor'],undefined);" = false := by kernel_rfl
example : accepted "class C{ static ['prototype']=42; };let c=new C();assert.sameValue(C['prototype'],42);" = false := by kernel_rfl
example : accepted "let a={ [1](){ return/*\n*/2; } };assert.sameValue(a[1](),2);" = false := by kernel_rfl
example : accepted "v\\u0061r obj={a:0};assert.sameValue(obj['a'],0);" = false := by kernel_rfl
example : accepted "var \\u006fbj={a:0};assert.sameValue(obj['a'],0);" = false := by kernel_rfl
example : accepted "var obj={ x(){ret\\u0075rn 2;} };assert.sameValue(obj['x'](),2);" = false := by kernel_rfl
example : accepted "var C=class { f(){return 1;} } var c=new C();assert.sameValue(c['f'](),1);" = false := by kernel_rfl
example : accepted "var obj={ \\u0030 :2 };assert.sameValue(obj[0],2);" = false := by kernel_rfl
example : accepted "var obj={ x\\u{-1} :2 };assert.sameValue(obj['x'],2);" = false := by kernel_rfl
example : accepted "var obj={ x\\u{110000}:2 };assert.sameValue(obj['x'],2);" = false := by kernel_rfl
example : accepted "var obj={ a:2 };assert.sameValue(obj['a'],2,illegal());" = false := by kernel_rfl
example : accepted "var obj={ ['name']:1 };assert.sameValue(obj['name'],1);" = false := by kernel_rfl
example : accepted "var obj={ __proto__:1 };assert.sameValue(obj['__proto__'],1);" = false := by kernel_rfl
example : accepted "var obj={ toString:1 };assert.sameValue(obj['toString'],1);" = false := by kernel_rfl
example : accepted "var obj={ [()\n=>{}]:1 };assert.sameValue(obj['x'],undefined);" = false := by kernel_rfl
example : accepted "var obj={ [function () { return 3; }]:1 };assert.sameValue(obj['x'],undefined);" = false := by kernel_rfl
example : accepted "function * g() { throw 9; } let o = {[g()]:2};assert.sameValue(o[String(g())],2);" = false := by kernel_rfl
example : accepted "function * g() { return 9; } let o = {[f()]:2};assert.sameValue(o[String(g())],2);" = false := by kernel_rfl
example : accepted "var C=class { st\\u0061tic a(){return 1;} };var c=new C();assert.sameValue(C['a'](),1);" = false := by kernel_rfl
example : accepted "var obj={ g\\u0065t a(){return 2;} };assert.sameValue(obj['a'],2);" = false := by kernel_rfl
example : accepted "var obj={ \\u0061\\u002d:8 };assert.sameValue(obj['a'],8);" = false := by kernel_rfl
example : accepted "var stringSet;let o={set x(param){otherSet=param;}};o['x']=3;assert.sameValue(stringSet,3);" = false := by kernel_rfl
example : accepted "var stringSet;let o={set x(param){stringSet=z;}};o['x']=3;assert.sameValue(stringSet,3);" = false := by kernel_rfl
example : accepted "var stringSet;let o={set x(stringSet){stringSet=stringSet;}};o['x']=3;assert.sameValue(stringSet,3);" = false := by kernel_rfl
example : accepted "var stringSet;let o={set x(param){stringSet=param;throw 1;}};o['x']=3;assert.sameValue(stringSet,3);" = false := by kernel_rfl
example : accepted "var stringSet;let o={set x(param){stringSet=param;}};o['x']=3;" = false := by kernel_rfl
example : accepted "var stringSet;let o={set x(param){stringSet=param;}};o['x']=3;assert.sameValue(stringSet,3);o['x']=4;" = false := by kernel_rfl
example : accepted "var stringSet;let o={set x(param){stringSet=param;}};o.prototype['x']=3;assert.sameValue(stringSet,3);" = false := by kernel_rfl
example : accepted "var globalThis;let o={set x(param){globalThis=param;}};o['x']=3;assert.sameValue(globalThis,3);" = false := by kernel_rfl
example : accepted "var parseInt;let o={set x(param){parseInt=param;}};o['x']=3;assert.sameValue(parseInt,3);" = false := by kernel_rfl
example : accepted "let o={ ['__lookupGetter__']:3 };assert.sameValue(o['__lookupGetter__'],3);" = false := by kernel_rfl
example : accepted "let o={ ['hasOwnProperty']:2 };assert.sameValue(o['hasOwnProperty'],2);" = false := by kernel_rfl
example : accepted "let o={0b2:1};assert.sameValue(o[2],1);" = false := by kernel_rfl
example : accepted "let o={0o18:1};assert.sameValue(o[18],1);" = false := by kernel_rfl
example : accepted "let o={0x:1};assert.sameValue(o[0],1);" = false := by kernel_rfl
example : accepted "let o={0x80000000:1};assert.sameValue(o[0],1);" = false := by kernel_rfl
example : accepted "let o={0x1g:1};assert.sameValue(o[1],1);" = false := by kernel_rfl
example : accepted "let o={1E++2:1};assert.sameValue(o[100],1);" = false := by kernel_rfl
example : accepted "let o={1e+:1};assert.sameValue(o[1],1);" = false := by kernel_rfl
example : accepted "let o={0o7n:1};assert.sameValue(o[7],1);" = false := by kernel_rfl
example : accepted "let o={0X0x0:1};assert.sameValue(o[0],1);" = false := by kernel_rfl
example : accepted "let o={0b_1:1};assert.sameValue(o[1],1);" = false := by kernel_rfl

end Tests

end JsProof.Test262.Classes.WithComputed
