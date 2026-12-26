import TestNegativeScopes
set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace JsProof.Test262.Negative.Scopes
#print axioms JsProof.Test262.Negative.Scopes.check
#print axioms JsProof.Test262.Negative.Scopes.layer_iff
#print axioms JsProof.Test262.Negative.Scopes.missing_before_derived
#print axioms JsProof.Test262.Negative.Scopes.resolved_iff
#print axioms JsProof.Test262.Negative.Scopes.separator_iff
#print axioms JsProof.Test262.Negative.Scopes.Permitted.checked
#print axioms JsProof.Test262.Negative.Scopes.explains
#print axioms JsProof.Test262.Negative.Scopes.sound
#print axioms JsProof.Test262.Negative.Scopes.rejects_sound
#print axioms JsProof.Test262.Negative.Scopes.both
#print axioms JsProof.Test262.Negative.Scopes.rejects_both
#print axioms JsProof.Test262.Negative.Scopes.SyntaxError.excludes
example : check false "class C { *g(){ yield * 1; } }" = none := by rfl
example : check true "class C { *g(){ yield * 1; } }" = none := by rfl
example : check false "class C { *g(){ yield/**/ * 1; } }" = none := by rfl
example : check true "class C { *g(){ yield/**/ * 1; } }" = none := by rfl
example : check false "class C { *g(){ yield 3 + (yield 4); } }" = none := by rfl
example : check true "class C { *g(){ yield 3 + (yield 4); } }" = none := by rfl
example : check false "class C { *g(){ (yield) ? yield : yield; } }" = none := by rfl
example : check true "class C { *g(){ (yield) ? yield : yield; } }" = none := by rfl
example : check false "class C { *g(){ function ok(){ x = 1; } } }" = none := by rfl
example : check true "class C { *g(){ function ok(){ x = 1; } } }" = none := by rfl
example : check false "class C { *g(){ (function(){var value;})() } }" = none := by rfl
example : check true "class C { *g(){ (function(){var value;})() } }" = none := by rfl
example : check false "class C { x = 42;\n*g(){} }" = none := by rfl
example : check true "class C { x = 42;\n*g(){} }" = none := by rfl
example : check false "class C { x = \"ok\";\n[0](){} }" = none := by rfl
example : check true "class C { x = \"ok\";\n[0](){} }" = none := by rfl
example : check false "class C { x\n*g(){} }" = none := by rfl
example : check true "class C { x\n*g(){} }" = none := by rfl
example : check false "class C { x\n[0](){} }" = none := by rfl
example : check true "class C { x\n[0](){} }" = none := by rfl
example : check false "class C { x\nm(){} }" = none := by rfl
example : check true "class C { x\nm(){} }" = none := by rfl
example : check false "class C { x/*\n*/m(){} }" = none := by rfl
example : check true "class C { x/*\n*/m(){} }" = none := by rfl
example : check false "class C { x = 1 // next\n m(){} }" = none := by rfl
example : check true "class C { x = 1 // next\n m(){} }" = none := by rfl
example : check false "class C { x = 1/* */m(){} }" = none := by rfl
example : check true "class C { x = 1/* */m(){} }" = none := by rfl
example : check false "class C { y = (()=>{}) == test; }" = none := by rfl
example : check true "class C { y = (()=>{}) == test; }" = none := by rfl
example : check false "class C { async m(){} }" = none := by rfl
example : check true "class C { async m(){} }" = none := by rfl
example : check false "class C { async function(){} }" = none := by rfl
example : check true "class C { async function(){} }" = none := by rfl
example : check false "class C { get x(){} }" = none := by rfl
example : check true "class C { get x(){} }" = none := by rfl
example : check false "class C { field = ()=>{}; m(){} }" = none := by rfl
example : check true "class C { field = ()=>{}; m(){} }" = none := by rfl
example : check false "class A {} class B {}" = none := by rfl
example : check true "class A {} class B {}" = none := by rfl
example : check false "{ class A {} } class A {}" = none := by rfl
example : check true "{ class A {} } class A {}" = none := by rfl
example : check false "var C=class A{}; class A {}" = none := by rfl
example : check true "var C=class A{}; class A {}" = none := by rfl
example : check false "class A{} var C=class A{}" = none := by rfl
example : check true "class A{} var C=class A{}" = none := by rfl
example : check false "class A extends (x => x){}" = none := by rfl
example : check true "class A extends (x => x){}" = none := by rfl
example : check false "class A extends (function(){}){}" = none := by rfl
example : check true "class A extends (function(){}){}" = none := by rfl
example : check false "class A extends class { #x; z=this.#x; } { #z; }" = none := by rfl
example : check true "class A extends class { #x; z=this.#x; } { #z; }" = none := by rfl
example : check false "class A extends class { z=this.#x; #x } { #x; y = this.#x; }" = none := by rfl
example : check true "class A extends class { z=this.#x; #x } { #x; y = this.#x; }" = none := by rfl
example : check false "class A extends class {} { #x; y = this.#x }" = none := by rfl
example : check true "class A extends class {} { #x; y = this.#x }" = none := by rfl
example : check false "class A extends class X {} {}" = none := by rfl
example : check true "class A extends class X {} {}" = none := by rfl
example : check false "class C { static { x: while(false){ break x; } } }" = none := by rfl
example : check true "class C { static { x: while(false){ break x; } } }" = none := by rfl
example : check false "class C { static { x: while(false){ continue x; } } }" = none := by rfl
example : check true "class C { static { x: while(false){ continue x; } } }" = none := by rfl
example : check false "class C { static { x: while(false){ break\ny; } } }" = none := by rfl
example : check true "class C { static { x: while(false){ break\ny; } } }" = none := by rfl
example : check false "class C { static { x: while(false){ continue/*\n*/y; } } }" = none := by rfl
example : check true "class C { static { x: while(false){ continue/*\n*/y; } } }" = none := by rfl
example : check false "class C { static { x: y: 0; } }" = none := by rfl
example : check true "class C { static { x: y: 0; } }" = none := by rfl
example : check false "class C { static { let x; var y; } }" = none := by rfl
example : check true "class C { static { let x; var y; } }" = none := by rfl
example : check false "class C { static { class Inner {} } }" = none := by rfl
example : check true "class C { static { class Inner {} } }" = none := by rfl
example : check false "class C { static { (class { [key](){} }); } }" = none := by rfl
example : check true "class C { static { (class { [key](){} }); } }" = none := by rfl
example : check false "class C { static { function f(){ return arguments; } } }" = none := by rfl
example : check true "class C { static { function f(){ return arguments; } } }" = none := by rfl
example : check false "class C { static { async function f(){ await 0; } } }" = none := by rfl
example : check true "class C { static { async function f(){ await 0; } } }" = none := by rfl
example : check false "class C { #x = 1; m(){const {x:v} = this;} }" = none := by rfl
example : check true "class C { #x = 1; m(){const {x:v} = this;} }" = none := by rfl
example : check false "class C extends B { m(){ return super.name; } }" = none := by rfl
example : check true "class C extends B { m(){ return super.name; } }" = none := by rfl
example : check false "class await {}" = none := by rfl
example : check true "class await {}" = none := by rfl
example : check false "var C = class aw\\u0061it {};" = none := by rfl
example : check true "var C = class aw\\u0061it {};" = none := by rfl
example : check false "class C { m(){ var await; } }" = none := by rfl
example : check true "class C { m(){ var await; } }" = none := by rfl
example : check false "class C { m(){ (function(){var await;})() } }" = none := by rfl
example : check true "class C { m(){ (function(){var await;})() } }" = none := by rfl
example : check false "class A { #x; m(){return this.#x;} }" = none := by rfl
example : check true "class A { #x; m(){return this.#x;} }" = none := by rfl
example : check false "class C { m(){let t = \"var yield;\";} }" = none := by rfl
example : check true "class C { m(){let t = \"var yield;\";} }" = none := by rfl
example : SyntaxError false "class C { *g(){ yield\n* 1; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { *g(){ yield\n* 1; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { *g(){ yield/* */ * 1; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { *g(){ yield/* */ * 1; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { *g(){ yield 2 + yield 3; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { *g(){ yield 2 + yield 3; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { *g(){ yield ? yield : yield; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { *g(){ yield ? yield : yield; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { *g(){ (function yield(){}) } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { *g(){ (function yield(){}) } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { *g(){ function f(){ yield = 1; } } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { *g(){ function f(){ yield = 1; } } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { *g(){ (function(){var yi\\u0065ld;})() } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { *g(){ (function(){var yi\\u0065ld;})() } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static async *#g(){ n+=1; return { ...(function(){var yield;})() }; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static async *#g(){ n+=1; return { ...(function(){var yield;})() }; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(){ (function(){var arguments;})() } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(){ (function(){var arguments;})() } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(){ function f(){ eval = 0; } } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(){ function f(){ eval = 0; } } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = 42\n*g(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = 42\n*g(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = \"str\"\n[0](){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = \"str\"\n[0](){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { field m(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { field m(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { field /**/ m(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { field /**/ m(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { field = 1 /**/ m(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { field = 1 /**/ m(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { y = ()=>{} == z; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { y = ()=>{} == z; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { async function f(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { async function f(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class A {} class A {}" := rejects_sound (by rfl)
example : SyntaxError true "class A {} class A {}" := rejects_sound (by rfl)
example : SyntaxError false "{class A {}; class \\u0041 {}}" := rejects_sound (by rfl)
example : SyntaxError true "{class A {}; class \\u0041 {}}" := rejects_sound (by rfl)
example : SyntaxError false "class C extends () => {} {}" := rejects_sound (by rfl)
example : SyntaxError true "class C extends () => {} {}" := rejects_sound (by rfl)
example : SyntaxError false "class C extends x => {} {}" := rejects_sound (by rfl)
example : SyntaxError true "class C extends x => {} {}" := rejects_sound (by rfl)
example : SyntaxError false "var C = class extends async () => {} {};" := rejects_sound (by rfl)
example : SyntaxError true "var C = class extends async () => {} {};" := rejects_sound (by rfl)
example : SyntaxError false "class C extends (x)=>[x.#k] { #k; }" := rejects_sound (by rfl)
example : SyntaxError true "class C extends (x)=>[x.#k] { #k; }" := rejects_sound (by rfl)
example : SyntaxError false "class C extends class { x=this.#q; } { #q; }" := rejects_sound (by rfl)
example : SyntaxError true "class C extends class { x=this.#q; } { #q; }" := rejects_sound (by rfl)
example : SyntaxError false "class C extends class extends class { z=this.#x; } { #x; } { #y; }" := rejects_sound (by rfl)
example : SyntaxError true "class C extends class extends class { z=this.#x; } { #x; } { #y; }" := rejects_sound (by rfl)
example : SyntaxError false "class C extends function(){ x=this.#q; } { #q; }" := rejects_sound (by rfl)
example : SyntaxError true "class C extends function(){ x=this.#q; } { #q; }" := rejects_sound (by rfl)
example : SyntaxError false "class C extends (function f(){with({});}()){}" := rejects_sound (by rfl)
example : SyntaxError true "class C extends (function f(){with({});}()){}" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { x: x: 0; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { x: x: 0; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { x: while(false){ break y; } } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { x: while(false){ break y; } } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { x: while(false){ continue y; } } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { x: while(false){ continue y; } } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { let x; let x; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { let x; let x; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { let x; var \\u0078; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { let x; var \\u0078; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { return; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { return; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { class await {} } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { class await {} } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { (class await {}); } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { (class await {}); } }" := rejects_sound (by rfl)
example : SyntaxError false "async function f() { class C { static { await 1; } } }" := rejects_sound (by rfl)
example : SyntaxError true "async function f() { class C { static { await 1; } } }" := rejects_sound (by rfl)
example : SyntaxError false "function* f() { class C { static { yield; } } }" := rejects_sound (by rfl)
example : SyntaxError true "function* f() { class C { static { yield; } } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { (class { [arg\\u0075ments](){} }); } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { (class { [arg\\u0075ments](){} }); } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x = 1; m(){ const {#x:v} = this; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x = 1; m(){ const {#x:v} = this; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C extends B { m(){return super.#x;} }" := rejects_sound (by rfl)
example : SyntaxError true "class C extends B { m(){return super.#x;} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x = 1; Child = class extends C { m(){return super.#x;} }; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x = 1; Child = class extends C { m(){return super.#x;} }; }" := rejects_sound (by rfl)
example : SyntaxError false "function f(){ this.#q; }" := rejects_sound (by rfl)
example : SyntaxError true "function f(){ this.#q; }" := rejects_sound (by rfl)
example : SyntaxError false "x={}; x.#q;" := rejects_sound (by rfl)
example : SyntaxError true "x={}; x.#q;" := rejects_sound (by rfl)
example : check false "function f(){ function f(){var yield;} }" = none := by rfl
example : check false "class C { *g(){ yield; *invalid; } }" = none := by rfl
example : check false "class C { static { x: while(false) { break/*comment*/y; } } }" = none := by rfl
example : check false "class C extends base(x) { m(){foo.#x;} }" = none := by rfl
example : check false "/*class A{} class A{}*/ 0;" = none := by rfl
example : check false "class C { *g(){yield" = none := by rfl
example : check false "class C { x = () => local.method(); }" = none := by rfl
example : check false "class C { x=0; #private;" = none := by rfl
example : check false "class C { static { class" = none := by rfl
example : ¬ SyntaxError false "class C { x\nm(){} }" :=
  JsProof.Test262.Negative.Scopes.control (claim := .field (.implicit true false))
    (by rfl) (.field .implicit)
#print axioms JsProof.Test262.Negative.Scopes.control
end JsProof.Test262.Negative.Scopes
