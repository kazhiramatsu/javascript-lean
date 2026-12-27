import Test262ClassElements
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.Elements.Item.lower
#print axioms JsProof.Test262.Classes.Elements.Subject.checked
#print axioms JsProof.Test262.Classes.Elements.Subject.public
#print axioms JsProof.Test262.Classes.Elements.Subject.decl
#print axioms JsProof.Test262.Classes.Elements.vector_declared
#print axioms JsProof.Test262.Classes.Elements.block
#print axioms JsProof.Test262.Classes.Elements.block_source
#print axioms JsProof.Test262.Classes.Elements.lexAll
#print axioms JsProof.Test262.Classes.Elements.escaped_not_modifier
#print axioms JsProof.Test262.Classes.Elements.fieldEnd
#print axioms JsProof.Test262.Classes.Elements.fieldEnd_source
#print axioms JsProof.Test262.Classes.Elements.item
#print axioms JsProof.Test262.Classes.Elements.items
#print axioms JsProof.Test262.Classes.Elements.subject
#print axioms JsProof.Test262.Classes.Elements.parse
#print axioms JsProof.Test262.Classes.Elements.names
#print axioms JsProof.Test262.Classes.Elements.collect_iff
#print axioms JsProof.Test262.Classes.Elements.names_iff
#print axioms JsProof.Test262.Classes.Elements.order
#print axioms JsProof.Test262.Classes.Elements.enumerate
#print axioms JsProof.Test262.Classes.Elements.private_invisible
#print axioms JsProof.Test262.Classes.Elements.private_field_invisible
#print axioms JsProof.Test262.Classes.Elements.resumeOne
#print axioms JsProof.Test262.Classes.Elements.resumed
#print axioms JsProof.Test262.Classes.Elements.gather
#print axioms JsProof.Test262.Classes.Elements.gather_iff
#print axioms JsProof.Test262.Classes.Elements.arrayCall
#print axioms JsProof.Test262.Classes.Elements.array_result
#print axioms JsProof.Test262.Classes.Elements.readData
#print axioms JsProof.Test262.Classes.Elements.through_get
#print axioms JsProof.Test262.Classes.Elements.eval
#print axioms JsProof.Test262.Classes.Elements.evalList
#print axioms JsProof.Test262.Classes.Elements.evalList_iff
#print axioms JsProof.Test262.Classes.Elements.sample
#print axioms JsProof.Test262.Classes.Elements.Subject.start
#print axioms JsProof.Test262.Classes.Elements.Subject.Ready
#print axioms JsProof.Test262.Classes.Elements.start_iff
#print axioms JsProof.Test262.Classes.Elements.sameArray
#print axioms JsProof.Test262.Classes.Elements.sameArray_iff
#print axioms JsProof.Test262.Classes.Elements.steps
#print axioms JsProof.Test262.Classes.Elements.steps_iff
#print axioms JsProof.Test262.Classes.Elements.Completes.at_comparison
#print axioms JsProof.Test262.Classes.Elements.Program.check
#print axioms JsProof.Test262.Classes.Elements.Program.check_iff
#print axioms JsProof.Test262.Classes.Elements.Pass
#print axioms JsProof.Test262.Classes.Elements.pass

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

-- Successful definitions and assertions.
example : accepted "class B{ q; static r; }var b=new B();assert.compareArray(Object.keys(b),['q']);assert.compareArray(Object.keys(B),['r']);assert.compareArray([b.q,B.r],[undefined,undefined]);" = true := by kernel_rfl
example : accepted "var A=class{ \\u0061sync\nx=12; } \nlet a=new A();assert.compareArray(Object.keys(a),['async','x']);assert.compareArray([a.x],[12]);" = true := by kernel_rfl
example : accepted "class A{ s\\u0074atic\r\n['f']=3; static s\\u0074atic\r\ng=4; }let a=new A();assert.compareArray(Object.keys(a),['static','f','g']);assert.compareArray(Object.keys(A),['static']);" = true := by kernel_rfl
example : accepted "class Q{ a\\u0063cessor/*\n*/#b=false;#c=null;read(){return [this.#b,this.#c,this.#b];} }const q=new Q();assert.compareArray(q.read(),[false,null,false]);assert.compareArray(Object.keys(q),['accessor']);" = true := by kernel_rfl
example : accepted "class A{ z; ['20']=8;['02']=2;['1']=1;['0']=4; }const a=new A();assert.compareArray(Object.keys(a),['0','1','20','z','02']);" = true := by kernel_rfl
example : accepted "class B{ ['12'](){return 5;} ['2'](){return 9;} m(){return 2;} }const b=new B();assert.compareArray(Object.getOwnPropertyNames(B.prototype),['2','12','constructor','m']);assert.compareArray([b.m()],[2]);" = true := by kernel_rfl
example : accepted "let V=class{ a=1;f(){return 5;} *g(){yield 7;} static f(){return 9;} };var v=new V();assert.compareArray([v.a,v.f(),v.g().next().value,V.f()],[1,5,7,9]);assert.compareArray(Object.keys(v),['a']);assert.compareArray(Object.getOwnPropertyNames(V.prototype),['constructor','f','g']);" = true := by kernel_rfl
example : accepted "class H{static #x=7; static #y=8;static both(){return [this.#y,this.#x];} }let h=new H();assert.compareArray(H.both(),[8,7]);assert.compareArray(Object.keys(H),[]);" = true := by kernel_rfl
example : accepted "class H{#a=2; a=3;both(){return [this.#a];} }let h=new H();assert.compareArray(h.both(),[2]);assert.compareArray([h.a],[3]);" = true := by kernel_rfl
example : accepted "class A{\\u{67}et;z=3;} let a=new A();assert.compareArray(Object.keys(a),['get','z']);" = true := by kernel_rfl
example : accepted "class A{ '\\u0061'=3;static [\"\\u0062\"]=false; }let a=new A();assert.compareArray([a.\\u0061,A.b],[3,false]);" = true := by kernel_rfl
example : accepted "class B{ /* first\n */x/*same*//**\r*/ y; }var b=new B();assert.compareArray(Object.keys(b),['x','y']);" = true := by kernel_rfl
example : accepted "class A{ static x=2; y=4 }var a=new A();assert.compareArray([A.x,a.y],[2,4]);" = true := by kernel_rfl
example : accepted "class A{m(){return '😀';}}let a=new A();assert.compareArray([a.m()],['\\ud83d\\ude00']);" = true := by kernel_rfl
example : accepted "class A{#x; f(){return [this.#x];}}let a=new A();assert.compareArray(a.f(),[undefined]);" = true := by kernel_rfl
example : accepted "class A{x\n*y(){yield 42;}}var a=new A();assert.compareArray([a.y().next().value],[42]);assert.compareArray(Object.keys(a),['x']);" = true := by kernel_rfl

-- Valid ASI boundaries rejected by the pinned Node parser.
example : accepted "class A{g\\u0065t\nx=1;}let a=new A();assert.compareArray(Object.keys(a),['get','x']);" = true := by kernel_rfl
example : accepted "class B{s\\u0065t/*\n*/r=2;}const b=new B();assert.compareArray([b.r],[2]);" = true := by kernel_rfl
example : accepted "class A{static g\\u0065t\nf(){return 3;}}var a=new A();assert.compareArray(Object.keys(A),['get']);assert.compareArray([a.f()],[3]);" = true := by kernel_rfl
example : accepted "class A{static s\\u0065t\n#b=1;read(){return [this.#b];}}var a=new A();assert.compareArray(a.read(),[1]);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class B{z; a;}let b=new B();assert.compareArray(Object.keys(b),['a','z']);" = false := by kernel_rfl
example : accepted "class B{z; a;}let b=new B();assert.compareArray(Object.keys(b),['z']);" = false := by kernel_rfl
example : accepted "class A{static z; }let a=new A();assert.compareArray(Object.keys(a),['z']);" = false := by kernel_rfl
example : accepted "class A{z;}let a=new A();assert.compareArray(Object.keys(A),['z']);" = false := by kernel_rfl
example : accepted "class A{#x=1;read(){return [this.#x];}}let a=new A();assert.compareArray(Object.keys(a),['#x']);" = false := by kernel_rfl
example : accepted "class A{#x=1;read(){return [this.#x];}}let a=new A();assert.compareArray(a.read(),[2]);" = false := by kernel_rfl
example : accepted "class B{*g(){yield 1;}}let b=new B();assert.compareArray([b.g().next().value],[undefined]);" = false := by kernel_rfl
example : accepted "class B{f(){return 2;}}let b=new B();assert.compareArray(Object.getOwnPropertyNames(B.prototype),['f']);" = false := by kernel_rfl
example : accepted "class A{z=1;}let a=new A();assert.compareArray([a.z],[1]);assert.compareArray([a.z],[false]);" = false := by kernel_rfl
example : accepted "class A{z=1;}let a=new A();assert.compareArray([a.z],[false]);assert.compareArray([a.z],[1]);" = false := by kernel_rfl
example : accepted "class A{x;['1']=0;}let a=new A();assert.compareArray(Object.keys(a),['x','1']);" = false := by kernel_rfl
example : accepted "class A{x=1;}let a=new A();assert.compareArray([a.x],['1']);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "class A{x;}let a=new A();" = false := by kernel_rfl
example : accepted "class A{x;}let a=new A();assert.compareArray(Object.keys(a),['x']);extra();" = false := by kernel_rfl
example : accepted "var A=class{x;} var a=new A();assert.compareArray([a.x],[undefined]);" = false := by kernel_rfl
example : accepted "class A{ x/**/ y=1;}let a=new A();assert.compareArray([a.y],[1]);" = false := by kernel_rfl
example : accepted "class A{ x/**/['y']=1;}let a=new A();assert.compareArray([a.y],[1]);" = false := by kernel_rfl
example : accepted "class A{ x/* }let a=new A();assert.compareArray([a.x],[1]);" = false := by kernel_rfl
example : accepted "class A{ x/* */ y=1;}let a=new A();assert.compareArray([a.y],[1]);" = false := by kernel_rfl
example : accepted "class A{ get\nx=1;}let a=new A();assert.compareArray([a.x],[1]);" = false := by kernel_rfl
example : accepted "class A{ set\nm(){return 2;}}let a=new A();assert.compareArray([a.m()],[2]);" = false := by kernel_rfl
example : accepted "class A{ g\\u0065t x=1;}let a=new A();assert.compareArray([a.x],[1]);" = false := by kernel_rfl
example : accepted "class A{ g\\u0065t x(){return 1;}}let a=new A();assert.compareArray([a.x()],[1]);" = false := by kernel_rfl
example : accepted "class A{ a=1\n['b']=2;}let a=new A();assert.compareArray([a.a],[1]);" = false := by kernel_rfl
example : accepted "class A{ a=1\n*b(){yield 2;} }let a=new A();assert.compareArray([a.a],[1]);" = false := by kernel_rfl
example : accepted "class A{ m(){return\n1;} }let a=new A();assert.compareArray([a.m()],[1]);" = false := by kernel_rfl
example : accepted "class A{ *m(){yield/*\n*/1;} }let a=new A();assert.compareArray([a.m().next().value],[1]);" = false := by kernel_rfl
example : accepted "class A{ # x=1; }let a=new A();assert.compareArray(Object.keys(a),[]);" = false := by kernel_rfl
example : accepted "class A{ #x; #x; }let a=new A();assert.compareArray(Object.keys(a),[]);" = false := by kernel_rfl
example : accepted "class A{ #x; static #x; }let a=new A();assert.compareArray(Object.keys(a),[]);" = false := by kernel_rfl
example : accepted "class A{ #x;f(){return [this.#x,this.#y];} }let a=new A();assert.compareArray(Object.keys(a),[]);" = false := by kernel_rfl
example : accepted "class A{ #x;static f(){return [this.#x];} }let a=new A();assert.compareArray(Object.keys(a),[]);" = false := by kernel_rfl
example : accepted "class A{ #x;f(){return [this.#x];} }let a=new A();assert.compareArray([a.f()],[undefined]);" = false := by kernel_rfl
example : accepted "class A{ f(){return 1;} }let a=new A();assert.compareArray(a.f(),[1]);" = false := by kernel_rfl
example : accepted "class A{ *g(){yield 3;} }let a=new A();assert.compareArray([a.g()],[3]);" = false := by kernel_rfl
example : accepted "class A{ constructor=1; }let a=new A();assert.compareArray(Object.keys(a),['constructor']);" = false := by kernel_rfl
example : accepted "class A{ #constructor=1; }let a=new A();assert.compareArray(Object.keys(a),[]);" = false := by kernel_rfl
example : accepted "class A{ static prototype=1; }let a=new A();assert.compareArray(Object.keys(A),['prototype']);" = false := by kernel_rfl
example : accepted "class A{ a=01; }let a=new A();assert.compareArray([a.a],[1]);" = false := by kernel_rfl
example : accepted "class A{ a=9007199254740992; }let a=new A();assert.compareArray(Object.keys(a),['a']);" = false := by kernel_rfl
example : accepted "class Object{a=1;}let a=new Object();assert.compareArray(Object.keys(a),['a']);" = false := by kernel_rfl
example : accepted "class A{a=1;}let assert=new A();assert.compareArray(Object.keys(assert),['a']);" = false := by kernel_rfl
example : accepted "class A{a=1;}let a=new A();assert.compareArray(Object.getOwnPropertyNames(A),['prototype']);" = false := by kernel_rfl
example : accepted "class A{a=1;}let a=new A();assert.compareArray([b.a],[1]);" = false := by kernel_rfl
example : accepted "class A{x;}let a=new A();assert.compareArray([a.missing],[undefined]);" = false := by kernel_rfl
example : accepted "class A{\\u0030=1;}let a=new A();assert.compareArray(Object.keys(a),['0']);" = false := by kernel_rfl

end Tests

end JsProof.Test262.Classes.Elements
