import TestNegativeFunctions
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace JsProof.Test262.Negative.FunctionErrors
#print axioms JsProof.Test262.Negative.FunctionErrors.simple_iff
#print axioms JsProof.Test262.Negative.FunctionErrors.Allowed.checked
#print axioms JsProof.Test262.Negative.FunctionErrors.Allowed.sloppy
#print axioms JsProof.Test262.Negative.FunctionErrors.parameter_conflict
#print axioms JsProof.Test262.Negative.FunctionErrors.no_private_method
#print axioms JsProof.Test262.Negative.FunctionErrors.unread
#print axioms JsProof.Test262.Negative.FunctionErrors.Isolated.exact_suffix
#print axioms JsProof.Test262.Negative.FunctionErrors.failure
#print axioms JsProof.Test262.Negative.FunctionErrors.check
#print axioms JsProof.Test262.Negative.FunctionErrors.explains
#print axioms JsProof.Test262.Negative.FunctionErrors.sound
#print axioms JsProof.Test262.Negative.FunctionErrors.rejects_sound
#print axioms JsProof.Test262.Negative.FunctionErrors.rejects_both
#print axioms JsProof.Test262.Negative.FunctionErrors.SyntaxError.excludes
example : check false "function f(){ }" = none := by rfl
example : check true "function f(){ }" = none := by rfl
example : check false "async function f(x){ return x; }" = none := by rfl
example : check true "async function f(x){ return x; }" = none := by rfl
example : check false "function* f(x){yield x;}" = none := by rfl
example : check true "function* f(x){yield x;}" = none := by rfl
example : check false "function* f(x){yield* [x];}" = none := by rfl
example : check true "function* f(x){yield* [x];}" = none := by rfl
example : check false "function* f(x){yield/**/ * [x];}" = none := by rfl
example : check true "function* f(x){yield/**/ * [x];}" = none := by rfl
example : check false "function* f(){yield 3 + (yield 4);}" = none := by rfl
example : check true "function* f(){yield 3 + (yield 4);}" = none := by rfl
example : check false "function* f(){(yield) ? 0 : 1;}" = none := by rfl
example : check true "function* f(){(yield) ? 0 : 1;}" = none := by rfl
example : check false "function f(a){var a;}" = none := by rfl
example : check true "function f(a){var a;}" = none := by rfl
example : check false "function f(a){{let a;}}" = none := by rfl
example : check true "function f(a){{let a;}}" = none := by rfl
example : check false "function f(a){function a(){}}" = none := by rfl
example : check true "function f(a){function a(){}}" = none := by rfl
example : check false "function f(x=0){let y;}" = none := by rfl
example : check true "function f(x=0){let y;}" = none := by rfl
example : check false "function f(){new.target;}" = none := by rfl
example : check true "function f(){new.target;}" = none := by rfl
example : check false "function f(){new.target.x=1;}" = none := by rfl
example : check true "function f(){new.target.x=1;}" = none := by rfl
example : check false "function f(){(new.target).x++;}" = none := by rfl
example : check true "function f(){(new.target).x++;}" = none := by rfl
example : check false "function f(){++new.target.x;}" = none := by rfl
example : check true "function f(){++new.target.x;}" = none := by rfl
example : check false "function* f(){(yield).x = 1;}" = none := by rfl
example : check true "function* f(){(yield).x = 1;}" = none := by rfl
example : check false "function* f(){yield x = 1;}" = none := by rfl
example : check true "function* f(){yield x = 1;}" = none := by rfl
example : check false "function* f(){yield * x = 1;}" = none := by rfl
example : check true "function* f(){yield * x = 1;}" = none := by rfl
example : check false "function f(){ /abc/g.test(x); }" = none := by rfl
example : check true "function f(){ /abc/g.test(x); }" = none := by rfl
example : check false "function f(){/* comment / */ 1;}" = none := by rfl
example : check true "function f(){/* comment / */ 1;}" = none := by rfl
example : check false "function f(){ \\u0061; }" = none := by rfl
example : check true "function f(){ \\u0061; }" = none := by rfl
example : check false "function f(){var a,b=2;(a=b).x=1;}" = none := by rfl
example : check true "function f(){var a,b=2;(a=b).x=1;}" = none := by rfl
example : check false "({m(){super.x;}});" = none := by rfl
example : check true "({m(){super.x;}});" = none := by rfl
example : check false "({async m(){super.x;}});" = none := by rfl
example : check true "({async m(){super.x;}});" = none := by rfl
example : check false "({get m(){return super.x;}});" = none := by rfl
example : check true "({get m(){return super.x;}});" = none := by rfl
example : check false "({set m(x){super.x=x;}});" = none := by rfl
example : check true "({set m(x){super.x=x;}});" = none := by rfl
example : check false "({async m(x=super.x){}});" = none := by rfl
example : check true "({async m(x=super.x){}});" = none := by rfl
example : check false "({get(){}, set(){}});" = none := by rfl
example : check true "({get(){}, set(){}});" = none := by rfl
example : check false "({async(){}});" = none := by rfl
example : check true "({async(){}});" = none := by rfl
example : check false "({async});" = none := by rfl
example : check true "({async});" = none := by rfl
example : check false "({__proto__:a,b:c});" = none := by rfl
example : check true "({__proto__:a,b:c});" = none := by rfl
example : check false "({__proto__:a,[\"__proto__\"]:b});" = none := by rfl
example : check true "({__proto__:a,[\"__proto__\"]:b});" = none := by rfl
example : check false "({__proto__:a,__proto__:b}=x);" = none := by rfl
example : check true "({__proto__:a,__proto__:b}=x);" = none := by rfl
example : check false "({x=1}=x);" = none := by rfl
example : check true "({x=1}=x);" = none := by rfl
example : check false "({let:x});" = none := by rfl
example : check true "({let:x});" = none := by rfl
example : check false "({[x]:x});" = none := by rfl
example : check true "({[x]:x});" = none := by rfl
example : check false "class C{#x;field={m(){return this.#x;}}}" = none := by rfl
example : check true "class C{#x;field={m(){return this.#x;}}}" = none := by rfl
example : check false "class C extends B{constructor(){super();}}" = none := by rfl
example : check true "class C extends B{constructor(){super();}}" = none := by rfl
example : check false "var af=([x], {x:y})=>1;" = none := by rfl
example : check true "var af=([x], {x:y})=>1;" = none := by rfl
example : check false "var af=x=>x;" = none := by rfl
example : check true "var af=x=>x;" = none := by rfl
example : check false "var af=(x=0)=>{};" = none := by rfl
example : check true "var af=(x=0)=>{};" = none := by rfl
example : check false "var af=( ...values )=>{};" = none := by rfl
example : check true "var af=( ...values )=>{};" = none := by rfl
example : check false "async(x)=>{var x;}" = none := by rfl
example : check true "async(x)=>{var x;}" = none := by rfl
example : check false "async\nfunction f(){}" = none := by rfl
example : check true "async\nfunction f(){}" = none := by rfl
example : check false "\\u0061sync\nfunction f(){}" = none := by rfl
example : check true "\\u0061sync\nfunction f(){}" = none := by rfl
example : check false "x\n++y;" = none := by rfl
example : check true "x\n++y;" = none := by rfl
example : check false "x/*\n*/--z;" = none := by rfl
example : check true "x/*\n*/--z;" = none := by rfl
example : check false "x++;" = none := by rfl
example : check true "x++;" = none := by rfl
example : check false "x--;" = none := by rfl
example : check true "x--;" = none := by rfl
example : check false "const tag = obj?.fn; tag`a`;" = none := by rfl
example : check true "const tag = obj?.fn; tag`a`;" = none := by rfl
example : check false "(obj?.f)`hello`;" = none := by rfl
example : check true "(obj?.f)`hello`;" = none := by rfl
example : check false "(f()``).x=1;" = none := by rfl
example : check true "(f()``).x=1;" = none := by rfl
example : check false "delete null;" = none := by rfl
example : check true "delete null;" = none := by rfl
example : check false "delete true;" = none := by rfl
example : check true "delete true;" = none := by rfl
example : check false "delete x.y;" = none := by rfl
example : check true "delete x.y;" = none := by rfl
example : check false "delete (a,b);" = none := by rfl
example : check true "delete (a,b);" = none := by rfl
example : check false "x=1;" = none := by rfl
example : check true "x=1;" = none := by rfl
example : check false "function f(a,a){}" = none := by rfl
example : SyntaxError true "function f(a,a){}" := rejects_sound (by rfl)
example : check false "function arguments(){}" = none := by rfl
example : SyntaxError true "function arguments(){}" := rejects_sound (by rfl)
example : check false "function eval(){}" = none := by rfl
example : SyntaxError true "function eval(){}" := rejects_sound (by rfl)
example : check false "(function arguments(){});" = none := by rfl
example : SyntaxError true "(function arguments(){});" := rejects_sound (by rfl)
example : check false "async function eval(){}" = none := by rfl
example : SyntaxError true "async function eval(){}" := rejects_sound (by rfl)
example : check false "var af=arguments=>1;" = none := by rfl
example : SyntaxError true "var af=arguments=>1;" := rejects_sound (by rfl)
example : check false "var af=(eval)=>0;" = none := by rfl
example : SyntaxError true "var af=(eval)=>0;" := rejects_sound (by rfl)
example : check false "var af=package=>1;" = none := by rfl
example : SyntaxError true "var af=package=>1;" := rejects_sound (by rfl)
example : check false "var af=yield=>1;" = none := by rfl
example : SyntaxError true "var af=yield=>1;" := rejects_sound (by rfl)
example : check false "function f(){eval=42;}" = none := by rfl
example : SyntaxError true "function f(){eval=42;}" := rejects_sound (by rfl)
example : check false "function f(){arguments=42;}" = none := by rfl
example : SyntaxError true "function f(){arguments=42;}" := rejects_sound (by rfl)
example : check false "function f(){function g(){var yield;}}" = none := by rfl
example : SyntaxError true "function f(){function g(){var yield;}}" := rejects_sound (by rfl)
example : check false "function f(){var obj={}; with(obj){} }" = none := by rfl
example : SyntaxError true "function f(){var obj={}; with(obj){} }" := rejects_sound (by rfl)
example : check false "delete name;" = none := by rfl
example : SyntaxError true "delete name;" := rejects_sound (by rfl)
example : check false "delete ((name));" = none := by rfl
example : SyntaxError true "delete ((name));" := rejects_sound (by rfl)
example : check false "void { set m(eval){} };" = none := by rfl
example : SyntaxError true "void { set m(eval){} };" := rejects_sound (by rfl)
example : check false "void { get m(){public=0;} };" = none := by rfl
example : SyntaxError true "void { get m(){public=0;} };" := rejects_sound (by rfl)
example : SyntaxError false "function f(x){let x;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(x){let x;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(x){const x=1;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(x){const x=1;}" := rejects_sound (by rfl)
example : SyntaxError false "async function f(a){let a;}" := rejects_sound (by rfl)
example : SyntaxError true "async function f(a){let a;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(x=super.x){}" := rejects_sound (by rfl)
example : SyntaxError true "function f(x=super.x){}" := rejects_sound (by rfl)
example : SyntaxError false "function f(x=super()){}" := rejects_sound (by rfl)
example : SyntaxError true "function f(x=super()){}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){super.x;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){super.x;}" := rejects_sound (by rfl)
example : SyntaxError false "async function foo(){super();}" := rejects_sound (by rfl)
example : SyntaxError true "async function foo(){super();}" := rejects_sound (by rfl)
example : SyntaxError false "async(bar)=>{let bar;}" := rejects_sound (by rfl)
example : SyntaxError true "async(bar)=>{let bar;}" := rejects_sound (by rfl)
example : SyntaxError false "async(foo)=>{super.p;}" := rejects_sound (by rfl)
example : SyntaxError true "async(foo)=>{super.p;}" := rejects_sound (by rfl)
example : SyntaxError false "async(foo=super())=>{}" := rejects_sound (by rfl)
example : SyntaxError true "async(foo=super())=>{}" := rejects_sound (by rfl)
example : SyntaxError false "async(a=await=>{})=>{}" := rejects_sound (by rfl)
example : SyntaxError true "async(a=await=>{})=>{}" := rejects_sound (by rfl)
example : SyntaxError false "async(a=(await)=>{})=>{}" := rejects_sound (by rfl)
example : SyntaxError true "async(a=(await)=>{})=>{}" := rejects_sound (by rfl)
example : SyntaxError false "async()=>{(x=await/r/g)=>{}}" := rejects_sound (by rfl)
example : SyntaxError true "async()=>{(x=await/r/g)=>{}}" := rejects_sound (by rfl)
example : SyntaxError false "async\n(foo)=>{}" := rejects_sound (by rfl)
example : SyntaxError true "async\n(foo)=>{}" := rejects_sound (by rfl)
example : SyntaxError false "\\u0061sync ()=>{}" := rejects_sound (by rfl)
example : SyntaxError true "\\u0061sync ()=>{}" := rejects_sound (by rfl)
example : SyntaxError false "var af=enum=>1;" := rejects_sound (by rfl)
example : SyntaxError true "var af=enum=>1;" := rejects_sound (by rfl)
example : SyntaxError false "var af=(x,x)=>1;" := rejects_sound (by rfl)
example : SyntaxError true "var af=(x,x)=>1;" := rejects_sound (by rfl)
example : SyntaxError false "var af=(x,...x)=>1;" := rejects_sound (by rfl)
example : SyntaxError true "var af=(x,...x)=>1;" := rejects_sound (by rfl)
example : SyntaxError false "var af=({y:x,x})=>1;" := rejects_sound (by rfl)
example : SyntaxError true "var af=({y:x,x})=>1;" := rejects_sound (by rfl)
example : SyntaxError false "var af=([x],...x)=>1;" := rejects_sound (by rfl)
example : SyntaxError true "var af=([x],...x)=>1;" := rejects_sound (by rfl)
example : SyntaxError false "var af=...x=>1;" := rejects_sound (by rfl)
example : SyntaxError true "var af=...x=>1;" := rejects_sound (by rfl)
example : SyntaxError false "var af=x\n=>x;" := rejects_sound (by rfl)
example : SyntaxError true "var af=x\n=>x;" := rejects_sound (by rfl)
example : SyntaxError false "var af=()/*\n*/=>{};" := rejects_sound (by rfl)
example : SyntaxError true "var af=()/*\n*/=>{};" := rejects_sound (by rfl)
example : SyntaxError false "function* f(){(x=yield)=>{}}" := rejects_sound (by rfl)
example : SyntaxError true "function* f(){(x=yield)=>{}}" := rejects_sound (by rfl)
example : SyntaxError false "var g=function* yield(){};" := rejects_sound (by rfl)
example : SyntaxError true "var g=function* yield(){};" := rejects_sound (by rfl)
example : SyntaxError false "(async function* await(){});" := rejects_sound (by rfl)
example : SyntaxError true "(async function* await(){});" := rejects_sound (by rfl)
example : SyntaxError false "function* f(){yield\n*1;}" := rejects_sound (by rfl)
example : SyntaxError true "function* f(){yield\n*1;}" := rejects_sound (by rfl)
example : SyntaxError false "function* f(){yield ? yield : yield;}" := rejects_sound (by rfl)
example : SyntaxError true "function* f(){yield ? yield : yield;}" := rejects_sound (by rfl)
example : SyntaxError false "function* g(){yield 1 + yield 2;}" := rejects_sound (by rfl)
example : SyntaxError true "function* g(){yield 1 + yield 2;}" := rejects_sound (by rfl)
example : SyntaxError false "function* f(){for(yield \"\" in {};;);}" := rejects_sound (by rfl)
example : SyntaxError true "function* f(){for(yield \"\" in {};;);}" := rejects_sound (by rfl)
example : SyntaxError false "function* f(){let\nyield 0;}" := rejects_sound (by rfl)
example : SyntaxError true "function* f(){let\nyield 0;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){let\nawait 0;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){let\nawait 0;}" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){await;}" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){await;}" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){(await 1)=1;}" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){(await 1)=1;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){new.target=1;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){new.target=1;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){++new.target;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){++new.target;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){(new.target)--;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){(new.target)--;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){n\\u0065w.target;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){n\\u0065w.target;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){new.t\\u0061rget;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){new.t\\u0061rget;}" := rejects_sound (by rfl)
example : SyntaxError false "function* f(){(yield)++;}" := rejects_sound (by rfl)
example : SyntaxError true "function* f(){(yield)++;}" := rejects_sound (by rfl)
example : SyntaxError false "function* f(){--(yield);}" := rejects_sound (by rfl)
example : SyntaxError true "function* f(){--(yield);}" := rejects_sound (by rfl)
example : SyntaxError false "function* f(){(yield)=1;}" := rejects_sound (by rfl)
example : SyntaxError true "function* f(){(yield)=1;}" := rejects_sound (by rfl)
example : SyntaxError false "var a,b=2;(a=b)=1;" := rejects_sound (by rfl)
example : SyntaxError true "var a,b=2;(a=b)=1;" := rejects_sound (by rfl)
example : SyntaxError false "function f(){var a,b=2;(a=b)=1;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){var a,b=2;(a=b)=1;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){this.#x;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){this.#x;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){(()=>{})().#x;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){(()=>{})().#x;}" := rejects_sound (by rfl)
example : SyntaxError false "var fn=function(){obj.#x;};" := rejects_sound (by rfl)
example : SyntaxError true "var fn=function(){obj.#x;};" := rejects_sound (by rfl)
example : SyntaxError false "function f(){\\A;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){\\A;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){&0;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){&0;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){# x}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){# x}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){/abc}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){/abc}" := rejects_sound (by rfl)
example : SyntaxError false "function f,g(){}" := rejects_sound (by rfl)
example : SyntaxError true "function f,g(){}" := rejects_sound (by rfl)
example : SyntaxError false "function base.m(){}" := rejects_sound (by rfl)
example : SyntaxError true "function base.m(){}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){} f(1,,2);" := rejects_sound (by rfl)
example : SyntaxError true "function f(){} f(1,,2);" := rejects_sound (by rfl)
example : SyntaxError false "function eval(){\"use strict\";}" := rejects_sound (by rfl)
example : SyntaxError true "function eval(){\"use strict\";}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){\"use strict\"\nvar static;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){\"use strict\"\nvar static;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){\"use strict\"; function g(){eval=1;}}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){\"use strict\"; function g(){eval=1;}}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){function g(){\"use strict\";var o={};with(o){}}}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){function g(){\"use strict\";var o={};with(o){}}}" := rejects_sound (by rfl)
example : SyntaxError false "({ __proto__:a, x:0,\"__proto__\":b });" := rejects_sound (by rfl)
example : SyntaxError true "({ __proto__:a, x:0,\"__proto__\":b });" := rejects_sound (by rfl)
example : SyntaxError false "({a=0});" := rejects_sound (by rfl)
example : SyntaxError true "({a=0});" := rejects_sound (by rfl)
example : SyntaxError false "({0});" := rejects_sound (by rfl)
example : SyntaxError true "({0});" := rejects_sound (by rfl)
example : SyntaxError false "({[name]});" := rejects_sound (by rfl)
example : SyntaxError true "({[name]});" := rejects_sound (by rfl)
example : SyntaxError false "({async async});" := rejects_sound (by rfl)
example : SyntaxError true "({async async});" := rejects_sound (by rfl)
example : SyntaxError false "({*foo});" := rejects_sound (by rfl)
example : SyntaxError true "({*foo});" := rejects_sound (by rfl)
example : SyntaxError false "({async\nfoo(){}});" := rejects_sound (by rfl)
example : SyntaxError true "({async\nfoo(){}});" := rejects_sound (by rfl)
example : SyntaxError false "({async function g(x){let x;}});" := rejects_sound (by rfl)
example : SyntaxError true "({async function g(x){let x;}});" := rejects_sound (by rfl)
example : SyntaxError false "({g\\u0065t m(){}});" := rejects_sound (by rfl)
example : SyntaxError true "({g\\u0065t m(){}});" := rejects_sound (by rfl)
example : SyntaxError false "({\\u0073et m(x){}});" := rejects_sound (by rfl)
example : SyntaxError true "({\\u0073et m(x){}});" := rejects_sound (by rfl)
example : SyntaxError false "({\\u0061sync *m(){}});" := rejects_sound (by rfl)
example : SyntaxError true "({\\u0061sync *m(){}});" := rejects_sound (by rfl)
example : SyntaxError false "({method(param){let param;}});" := rejects_sound (by rfl)
example : SyntaxError true "({method(param){let param;}});" := rejects_sound (by rfl)
example : SyntaxError false "({*g(a=super()){}});" := rejects_sound (by rfl)
example : SyntaxError true "({*g(a=super()){}});" := rejects_sound (by rfl)
example : SyntaxError false "({async m(){super();}});" := rejects_sound (by rfl)
example : SyntaxError true "({async m(){super();}});" := rejects_sound (by rfl)
example : SyntaxError false "var o={#m(){}};" := rejects_sound (by rfl)
example : SyntaxError true "var o={#m(){}};" := rejects_sound (by rfl)
example : SyntaxError false "class C{field={get #m(){}}}" := rejects_sound (by rfl)
example : SyntaxError true "class C{field={get #m(){}}}" := rejects_sound (by rfl)
example : SyntaxError false "void {set x(eval){\"use strict\";}};" := rejects_sound (by rfl)
example : SyntaxError true "void {set x(eval){\"use strict\";}};" := rejects_sound (by rfl)
example : SyntaxError false "class C{static{function await(){}}}" := rejects_sound (by rfl)
example : SyntaxError true "class C{static{function await(){}}}" := rejects_sound (by rfl)
example : SyntaxError false "class C{static{({await});}}" := rejects_sound (by rfl)
example : SyntaxError true "class C{static{({await});}}" := rejects_sound (by rfl)
example : SyntaxError false "class C{constructor(){super()?.x;}}" := rejects_sound (by rfl)
example : SyntaxError true "class C{constructor(){super()?.x;}}" := rejects_sound (by rfl)
example : SyntaxError false "x\n++;" := rejects_sound (by rfl)
example : SyntaxError true "x\n++;" := rejects_sound (by rfl)
example : SyntaxError false "x --;" := rejects_sound (by rfl)
example : SyntaxError true "x --;" := rejects_sound (by rfl)
example : SyntaxError false "x/* */++;" := rejects_sound (by rfl)
example : SyntaxError true "x/* */++;" := rejects_sound (by rfl)
example : SyntaxError false "f()``=1;" := rejects_sound (by rfl)
example : SyntaxError true "f()``=1;" := rejects_sound (by rfl)
example : SyntaxError false "(o.f()``)=1;" := rejects_sound (by rfl)
example : SyntaxError true "(o.f()``)=1;" := rejects_sound (by rfl)
example : SyntaxError false "/0/=1;" := rejects_sound (by rfl)
example : SyntaxError true "/0/=1;" := rejects_sound (by rfl)
example : SyntaxError false "import.meta=1;" := rejects_sound (by rfl)
example : SyntaxError true "import.meta=1;" := rejects_sound (by rfl)
example : SyntaxError false "() => {} = 1;" := rejects_sound (by rfl)
example : SyntaxError true "() => {} = 1;" := rejects_sound (by rfl)
example : SyntaxError false "yield x=1;" := rejects_sound (by rfl)
example : SyntaxError true "yield x=1;" := rejects_sound (by rfl)
example : SyntaxError false "yield * x = 1;" := rejects_sound (by rfl)
example : SyntaxError true "yield * x = 1;" := rejects_sound (by rfl)
example : SyntaxError false "(yield * x)=1;" := rejects_sound (by rfl)
example : SyntaxError true "(yield * x)=1;" := rejects_sound (by rfl)
example : SyntaxError false "null?.`text`;" := rejects_sound (by rfl)
example : SyntaxError true "null?.`text`;" := rejects_sound (by rfl)
example : SyntaxError false "null?.fn\n`text`;" := rejects_sound (by rfl)
example : SyntaxError true "null?.fn\n`text`;" := rejects_sound (by rfl)
example : check false "f()=1;" = none := by rfl
example : check false "function f(){ x" = none := by rfl
example : check false "function* g(){yield" = none := by rfl
example : check false "({async" = none := by rfl
example : check false "class C { field = { get #" = none := by rfl
example : check false "({ [x] : 1, foo: 0 });" = none := by rfl
example : check false "(a?.x)`hello`;" = none := by rfl
example : check false "({__proto__:a,...x,__proto__:b});" = none := by rfl
example : check false "x\n++;" = some (.noLine .postfix true) := by rfl
example : check false "x\n++y;" = none := by rfl
example : check false "({ get #x(){} });" = some (.property .privateName) := by rfl
example : ¬ SyntaxError false "x++;" := by
  refine control (claim := ⟨[.noLine .postfix false], []⟩) (by rfl) ?_
  intro q mem
  cases mem with
  | head => exact .noLine
  | tail _ absent => cases absent
#print axioms JsProof.Test262.Negative.FunctionErrors.control
end JsProof.Test262.Negative.FunctionErrors
